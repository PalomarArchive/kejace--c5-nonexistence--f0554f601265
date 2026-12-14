module

public import IntegrableSystems.BHCC.ZeroGradAllDeg.ProperZeroOrbits12

/-!
# Proper-Zero Strata Exclusion: Orbits with `|Z| = 3` (`ProperZeroOrbits3.lean`)

Closes the two reversal orbits with 3 zero Segre gradient coordinates:
- `Z = {0, 1, 2}` (`r 0 = r 1 = r 2 = 0`, `r 3 ≠ 0`, `S_Z = {vtx 7}`)
- `Z = {0, 2, 3}` (`r 0 = r 2 = r 3 = 0`, `r 1 ≠ 0`, `S_Z = {vtx 13}`)

For each orbit, order-`n` equations (`ruleC4`, `ruleBloc`, `pullback_C1`/`C2`, `phiPart_adj_eq`)
reduce `Phi_n` either directly to `C c0 * X vSZ ^ n` (when `(-r p) ^ (n - 1) ≠ 1`) or to a
7-parameter (`Z = {0, 1, 2}`) / 4-parameter (`Z = {0, 2, 3}`) family with `(-r p) ^ (n - 1) = 1`.
In the latter case, pointwise evaluations of `eval_order_2n_sub_1_eq_update_zero` kill every
remaining parameter unconditionally for all `n ≥ 2` in `CharZero K`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg

set_option linter.unusedSimpArgs false

open Cube MvPolynomial ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert

section SharedZ3

variable {K : Type*} [Field K]

/-- Generalization of `eq_zero_of_eval₂_up1Poly_eq_zero_of_vars_subset` allowing one vertex `vSZ ∈ S`
to map to `C s_val * X idx_SZ` (`s_val ≠ 0`), while all other `u ∈ S` map to `X idx_u`, with all
mapped `Fin 26` indices pairwise distinct on `S`. -/
theorem eq_zero_of_eval₂_up1Poly_eq_zero_scaled {r : Fin 4 → K} {i : Fin 5}
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Vertex 4)}
    (hS : ∀ u, u ∉ S → Q.degreeOf u = 0)
    (f : Vertex 4 → Fin 26) (sc : Vertex 4 → K)
    (hf_inj : Set.InjOn f S)
    (hsc_ne : ∀ u ∈ S, sc u ≠ 0)
    (hup : ∀ u ∈ S, up1Poly r i u = C (sc u) * X (f u))
    (hzero : eval₂ C (up1Poly r i) Q = 0) :
    Q = 0 := by
  classical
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
        if t = s then Q.coeff s * ∏ u ∈ s.support, sc u ^ s u else 0 := by
    intro t ht
    have ht_sub : ∀ u ∈ t.support, u ∈ S := fun u hu ↦ by
      by_contra hnot
      have hpos : 0 < t u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hle := (monomial_le_degreeOf u ht).trans_eq (hS u hnot)
      omega
    have heval_mon : eval₂ C (up1Poly r i) (monomial t (Q.coeff t)) =
        monomial (Finsupp.mapDomain f t) (Q.coeff t * ∏ u ∈ t.support, sc u ^ t u) := by
      rw [eval₂_monomial, Finsupp.prod]
      have hprod : ∏ u ∈ t.support, up1Poly r i u ^ t u =
          ∏ u ∈ t.support, (C (sc u ^ t u) * (X (f u) : MvPolynomial (Fin 26) K) ^ t u) :=
        Finset.prod_congr rfl fun u hu ↦ by
          rw [hup u (ht_sub u hu), mul_pow, map_pow]
      rw [hprod, Finset.prod_mul_distrib, ← map_prod]
      have hXpow : ∀ (T : Finset (Vertex 4)),
          ∏ u ∈ T, (X (f u) : MvPolynomial (Fin 26) K) ^ t u =
            monomial (∑ u ∈ T, Finsupp.single (f u) (t u)) 1 := by
        intro T; induction T using Finset.induction_on with
        | empty => simp [monomial_zero']
        | @insert u T huT ihT =>
          rw [Finset.prod_insert huT, Finset.sum_insert huT, X_pow_eq_monomial, ihT,
              monomial_mul_monomial, one_mul]
      rw [hXpow t.support]
      have hmap_sum : Finsupp.mapDomain f t = ∑ u ∈ t.support, Finsupp.single (f u) (t u) := by
        rw [Finsupp.mapDomain, Finsupp.sum]
      rw [← hmap_sum, ← mul_assoc, ← map_mul, monomial_eq, monomial_eq, map_one, one_mul]
    rw [heval_mon, coeff_monomial]
    by_cases hts : t = s
    · subst hts; simp
    · rw [ite_eq_right hts]
      have hne_md : Finsupp.mapDomain f t ≠ Finsupp.mapDomain f s := by
        intro heq; apply hts; ext u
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
        · have htu : t u = 0 := by by_contra h0; exact hu (ht_sub u (Finsupp.mem_support_iff.mpr h0))
          have hsu : s u = 0 := by by_contra h0; exact hu (hs_sub u (Finsupp.mem_support_iff.mpr h0))
          rw [htu, hsu]
      rw [ite_eq_right hne_md]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Q.support s, ite_eq_left hs_mem] at hc
  have hprod_ne : (∏ u ∈ s.support, sc u ^ s u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ (hsc_ne u (hs_sub u hu))
  exact hne ((mul_eq_zero.mp hc).resolve_right hprod_ne)

/-- The canonical 15-term polynomial template for `|Z| = 3` strata (`S_Z = {vSZ}`,
lower surviving vertices `a1, a2, a3`, upper surviving vertices `b1, b2, b3`). -/
noncomputable def phiZ3 (vSZ a1 a2 a3 b1 b2 b3 : Vertex 4) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) : MvPolynomial (Vertex 4) K :=
  C c0 * X vSZ ^ n
  + C c1 * X a1 * X vSZ ^ (n - 1)
  + C c2 * X a2 * X vSZ ^ (n - 1)
  + C c3 * X a3 * X vSZ ^ (n - 1)
  + C c12 * X a1 * X a2 * X vSZ ^ (n - 2)
  + C c13 * X a1 * X a3 * X vSZ ^ (n - 2)
  + C c23 * X a2 * X a3 * X vSZ ^ (n - 2)
  + (if 3 ≤ n then C c123 * X a1 * X a2 * X a3 * X vSZ ^ (n - 3) else 0)
  + C d1 * X b1 * X vSZ ^ (n - 1)
  + C d2 * X b2 * X vSZ ^ (n - 1)
  + C d3 * X b3 * X vSZ ^ (n - 1)
  + C d12 * X b1 * X b2 * X vSZ ^ (n - 2)
  + C d13 * X b1 * X b3 * X vSZ ^ (n - 2)
  + C d23 * X b2 * X b3 * X vSZ ^ (n - 2)
  + (if 3 ≤ n then C d123 * X b1 * X b2 * X b3 * X vSZ ^ (n - 3) else 0)

set_option maxHeartbeats 600000 in
/-- Universal `|Z| = 3` decomposition: any homogeneous degree-`n` (`2 ≤ n`) polynomial supported on
`{vSZ, a1, a2, a3, b1, b2, b3}`, multiaffine outside `vSZ`, and with no cross-terms between
`{a1, a2, a3}` and `{b1, b2, b3}`, equals `phiZ3 ...` for explicit coefficients! -/
theorem decomp_Z3_split {Phi : MvPolynomial (Vertex 4) K} {n : ℕ} (hn2 : 2 ≤ n)
    (hhom : Phi.IsHomogeneous n)
    {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup)
    (hindep : ∀ u, u ∉ ({vSZ, a1, a2, a3, b1, b2, b3} : Finset (Vertex 4)) → Phi.degreeOf u = 0)
    (hma : ∀ u ∈ ({a1, a2, a3, b1, b2, b3} : Finset (Vertex 4)), Phi.degreeOf u ≤ 1)
    (hnocross : ∀ u ∈ ({a1, a2, a3} : Finset (Vertex 4)), ∀ w ∈ ({b1, b2, b3} : Finset (Vertex 4)),
      (pderiv u Phi).degreeOf w = 0) :
    ∃ c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K,
      Phi = phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 := by
  classical
  -- Extract the 15 explicit `Finsupp`s and verify every `s ∈ Phi.support` is one of them!
  let m0 : Vertex 4 →₀ ℕ := Finsupp.single vSZ n
  let ma1 : Vertex 4 →₀ ℕ := Finsupp.single a1 1 + Finsupp.single vSZ (n - 1)
  let ma2 : Vertex 4 →₀ ℕ := Finsupp.single a2 1 + Finsupp.single vSZ (n - 1)
  let ma3 : Vertex 4 →₀ ℕ := Finsupp.single a3 1 + Finsupp.single vSZ (n - 1)
  let ma12 : Vertex 4 →₀ ℕ := Finsupp.single a1 1 + Finsupp.single a2 1 + Finsupp.single vSZ (n - 2)
  let ma13 : Vertex 4 →₀ ℕ := Finsupp.single a1 1 + Finsupp.single a3 1 + Finsupp.single vSZ (n - 2)
  let ma23 : Vertex 4 →₀ ℕ := Finsupp.single a2 1 + Finsupp.single a3 1 + Finsupp.single vSZ (n - 2)
  let ma123 : Vertex 4 →₀ ℕ := Finsupp.single a1 1 + Finsupp.single a2 1 + Finsupp.single a3 1 + Finsupp.single vSZ (n - 3)
  let mb1 : Vertex 4 →₀ ℕ := Finsupp.single b1 1 + Finsupp.single vSZ (n - 1)
  let mb2 : Vertex 4 →₀ ℕ := Finsupp.single b2 1 + Finsupp.single vSZ (n - 1)
  let mb3 : Vertex 4 →₀ ℕ := Finsupp.single b3 1 + Finsupp.single vSZ (n - 1)
  let mb12 : Vertex 4 →₀ ℕ := Finsupp.single b1 1 + Finsupp.single b2 1 + Finsupp.single vSZ (n - 2)
  let mb13 : Vertex 4 →₀ ℕ := Finsupp.single b1 1 + Finsupp.single b3 1 + Finsupp.single vSZ (n - 2)
  let mb23 : Vertex 4 →₀ ℕ := Finsupp.single b2 1 + Finsupp.single b3 1 + Finsupp.single vSZ (n - 2)
  let mb123 : Vertex 4 →₀ ℕ := Finsupp.single b1 1 + Finsupp.single b2 1 + Finsupp.single b3 1 + Finsupp.single vSZ (n - 3)
  refine ⟨Phi.coeff m0, Phi.coeff ma1, Phi.coeff ma2, Phi.coeff ma3,
    Phi.coeff ma12, Phi.coeff ma13, Phi.coeff ma23, Phi.coeff ma123,
    Phi.coeff mb1, Phi.coeff mb2, Phi.coeff mb3,
    Phi.coeff mb12, Phi.coeff mb13, Phi.coeff mb23, Phi.coeff mb123, ?_⟩
  -- Rewrite every term of `phiZ3` as a single `monomial`!
  have h1 : ∀ (c : K) (u : Vertex 4) (k : ℕ), C c * X u * X vSZ ^ k = monomial (Finsupp.single u 1 + Finsupp.single vSZ k) c := by
    intro c u k; rw [mul_assoc, X_pow_eq_monomial, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  have h2 : ∀ (c : K) (u v : Vertex 4) (k : ℕ), C c * X u * X v * X vSZ ^ k =
      monomial (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single vSZ k) c := by
    intro c u v k
    rw [mul_assoc (C c), mul_assoc (C c), X_pow_eq_monomial, X, X, monomial_mul_monomial, monomial_mul_monomial,
        one_mul, one_mul, C_mul_monomial, mul_one, add_assoc]
  have h3 : ∀ (c : K) (u v w : Vertex 4) (k : ℕ), C c * X u * X v * X w * X vSZ ^ k =
      monomial (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 + Finsupp.single vSZ k) c := by
    intro c u v w k
    rw [mul_assoc (C c), mul_assoc (C c), mul_assoc (C c), X_pow_eq_monomial, X, X, X,
        monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
        one_mul, one_mul, one_mul, C_mul_monomial, mul_one, add_assoc, add_assoc]
  -- Pairwise distinctness of the 7 vertices from `hdist`:
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  -- Every `s ∈ Phi.support` is in the finset `M` of the 15 (or 13 if `n = 2`) monomials!
  let L15 : List (Vertex 4 →₀ ℕ) := [m0, ma1, ma2, ma3, ma12, ma13, ma23, ma123, mb1, mb2, mb3, mb12, mb13, mb23, mb123]
  let L13 : List (Vertex 4 →₀ ℕ) := [m0, ma1, ma2, ma3, ma12, ma13, ma23, mb1, mb2, mb3, mb12, mb13, mb23]
  let M : Finset (Vertex 4 →₀ ℕ) := if 3 ≤ n then L15.toFinset else L13.toFinset
  have hPhi_eq_sum : Phi = ∑ s ∈ M, monomial s (Phi.coeff s) := by
    conv_lhs => rw [Phi.as_sum]
    refine Finset.sum_subset ?_ (fun s _ hnot ↦ by rw [notMem_support_iff.mp hnot, map_zero])
    intro s hs
    have hother : ∀ u, u ∉ ({vSZ, a1, a2, a3, b1, b2, b3} : Finset (Vertex 4)) → s u = 0 := fun u hu ↦
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hs).trans_eq (hindep u hu))
    have hle1 : ∀ u ∈ ({a1, a2, a3, b1, b2, b3} : Finset (Vertex 4)), s u ≤ 1 := fun u hu ↦
      (monomial_le_degreeOf u hs).trans (hma u hu)
    have hnoc : ∀ u ∈ ({a1, a2, a3} : Finset (Vertex 4)), ∀ w ∈ ({b1, b2, b3} : Finset (Vertex 4)),
        s u = 0 ∨ s w = 0 := by
      intro u hu w hw
      by_contra hboth; push Not at hboth
      have hu1 : 1 ≤ s u := Nat.pos_of_ne_zero hboth.1
      have hw1 : 1 ≤ s w := Nat.pos_of_ne_zero hboth.2
      have hne_uw : u ≠ w := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> assumption
      let s' : Vertex 4 →₀ ℕ := s - Finsupp.single u 1
      have hs'_add : s' + Finsupp.single u 1 = s := by
        ext x; by_cases hx : x = u
        · subst hx; simp [s']; omega
        · simp [s', hx]
      have hs'_w : s' w = s w := by simp [s', Ne.symm hne_uw]
      have hpd_ne : (pderiv u Phi).coeff s' ≠ 0 := by
        rw [coeff_pderiv, hs'_add]
        have hpos_k : ((s' u : K) + 1) ≠ 0 := by
          have : ((s' u : K) + 1) = ((s' u + 1 : ℕ) : K) := by push_cast; rfl
          -- wait: `CharZero K` not assumed here! Wait: `s u = 1` so `s' u = 0`, so `(s' u : K) + 1 = 1 ≠ 0` in ANY field!
          have hs'u0 : s' u = 0 := by
            have := hle1 u (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
            simp [s']; omega
          simp [hs'u0]
        exact mul_ne_zero (mem_support_iff.mp hs) hpos_k
      have hle_w := (monomial_le_degreeOf w (mem_support_iff.mpr hpd_ne)).trans_eq (hnocross u hu w hw)
      omega
    have hsdeg : s.degree = n := by
      change ∑ x ∈ _, _ = n
      simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hs)
    have hdeg_sum : s.degree = s vSZ + s a1 + s a2 + s a3 + s b1 + s b2 + s b3 := by
      change ∑ u ∈ s.support, s u = _
      have hsub : s.support ⊆ {vSZ, a1, a2, a3, b1, b2, b3} := fun u hu ↦ by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hu (hother u hnot)
      rw [Finset.sum_subset hsub (fun u _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
      repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)]
      rw [Finset.sum_singleton]; omega
    -- Case split on the 6 binary values `s a1, s a2, s a3, s b1, s b2, s b3 ∈ {0, 1}`!
    have ha1_le := hle1 a1 (by simp); have ha2_le := hle1 a2 (by simp); have ha3_le := hle1 a3 (by simp)
    have hb1_le := hle1 b1 (by simp); have hb2_le := hle1 b2 (by simp); have hb3_le := hle1 b3 (by simp)
    have hmatch : ∀ (t : Vertex 4 →₀ ℕ),
        (t vSZ = s vSZ ∧ t a1 = s a1 ∧ t a2 = s a2 ∧ t a3 = s a3 ∧ t b1 = s b1 ∧ t b2 = s b2 ∧ t b3 = s b3) →
        (∀ u, u ∉ ({vSZ, a1, a2, a3, b1, b2, b3} : Finset (Vertex 4)) → t u = 0) → s = t := by
      intro t ht hto; ext u
      by_cases hu : u ∈ ({vSZ, a1, a2, a3, b1, b2, b3} : Finset (Vertex 4))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [hother u hu, hto u hu]
    have hA_or_B : (s b1 = 0 ∧ s b2 = 0 ∧ s b3 = 0) ∨ (s a1 = 0 ∧ s a2 = 0 ∧ s a3 = 0) := by
      by_cases hA : s a1 = 0 ∧ s a2 = 0 ∧ s a3 = 0
      · exact Or.inr hA
      · left
        have hex : ∃ u ∈ ({a1, a2, a3} : Finset (Vertex 4)), s u ≠ 0 := by
          by_contra h; push Not at h
          exact hA ⟨h a1 (by simp), h a2 (by simp), h a3 (by simp)⟩
        obtain ⟨u, hu, hsu⟩ := hex
        exact ⟨(hnoc u hu b1 (by simp)).resolve_left hsu,
               (hnoc u hu b2 (by simp)).resolve_left hsu,
               (hnoc u hu b3 (by simp)).resolve_left hsu⟩
    -- Now check all 8 + 7 cases cleanly!
    rcases hA_or_B with ⟨hb1z, hb2z, hb3z⟩ | ⟨ha1z, ha2z, ha3z⟩
    · interval_cases ha1v : s a1 <;> interval_cases ha2v : s a2 <;> interval_cases ha3v : s a3
      · have hs_eq : s = m0 := hmatch m0 (by simp [m0, hva1, hva2, hva3, hvb1, hvb2, hvb3]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [m0, Ne.symm hu.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = ma3 := hmatch ma3 (by simp [ma3, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha13, ha23, hab31, hab32, hab33, Ne.symm hva3, Ne.symm ha13, Ne.symm ha23, Ne.symm hab31, Ne.symm hab32, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma3, Ne.symm hu.1, Ne.symm hu.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = ma2 := hmatch ma2 (by simp [ma2, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha23, hab21, hab22, hab23, Ne.symm hva2, Ne.symm ha12, Ne.symm ha23, Ne.symm hab21, Ne.symm hab22, Ne.symm hab23]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma2, Ne.symm hu.1, Ne.symm hu.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = ma23 := hmatch ma23 (by simp [ma23, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha13, ha23, hab21, hab22, hab23, hab31, hab32, hab33, Ne.symm hva2, Ne.symm hva3, Ne.symm ha12, Ne.symm ha13, Ne.symm ha23, Ne.symm hab21, Ne.symm hab22, Ne.symm hab23, Ne.symm hab31, Ne.symm hab32, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma23, Ne.symm hu.1, Ne.symm hu.2.2.1, Ne.symm hu.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = ma1 := hmatch ma1 (by simp [ma1, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha13, hab11, hab12, hab13, Ne.symm hva1, Ne.symm ha12, Ne.symm ha13, Ne.symm hab11, Ne.symm hab12, Ne.symm hab13]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma1, Ne.symm hu.1, Ne.symm hu.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = ma13 := hmatch ma13 (by simp [ma13, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha13, ha23, hab11, hab12, hab13, hab31, hab32, hab33, Ne.symm hva1, Ne.symm hva3, Ne.symm ha12, Ne.symm ha13, Ne.symm ha23, Ne.symm hab11, Ne.symm hab12, Ne.symm hab13, Ne.symm hab31, Ne.symm hab32, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma13, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = ma12 := hmatch ma12 (by simp [ma12, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha13, ha23, hab11, hab12, hab13, hab21, hab22, hab23, Ne.symm hva1, Ne.symm hva2, Ne.symm ha12, Ne.symm ha13, Ne.symm ha23, Ne.symm hab11, Ne.symm hab12, Ne.symm hab13, Ne.symm hab21, Ne.symm hab22, Ne.symm hab23]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma12, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hn3 : 3 ≤ n := by omega
        have hs_eq : s = ma123 := hmatch ma123 (by simp [ma123, hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha13, ha23, hab11, hab12, hab13, hab21, hab22, hab23, hab31, hab32, hab33, Ne.symm hva1, Ne.symm hva2, Ne.symm hva3, Ne.symm ha12, Ne.symm ha13, Ne.symm ha23, Ne.symm hab11, Ne.symm hab12, Ne.symm hab13, Ne.symm hab21, Ne.symm hab22, Ne.symm hab23, Ne.symm hab31, Ne.symm hab32, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [ma123, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2.1, Ne.symm hu.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15]; rw [ite_eq_left hn3]; simp
    · interval_cases hb1v : s b1 <;> interval_cases hb2v : s b2 <;> interval_cases hb3v : s b3
      · have hs_eq : s = m0 := hmatch m0 (by simp [m0, hva1, hva2, hva3, hvb1, hvb2, hvb3]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [m0, Ne.symm hu.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = mb3 := hmatch mb3 (by simp [mb3, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb13, hb23, hab13, hab23, hab33, Ne.symm hvb3, Ne.symm hb13, Ne.symm hb23, Ne.symm hab13, Ne.symm hab23, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb3, Ne.symm hu.1, Ne.symm hu.2.2.2.2.2.2])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = mb2 := hmatch mb2 (by simp [mb2, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb12, hb23, hab12, hab22, hab32, Ne.symm hvb2, Ne.symm hb12, Ne.symm hb23, Ne.symm hab12, Ne.symm hab22, Ne.symm hab32]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb2, Ne.symm hu.1, Ne.symm hu.2.2.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = mb23 := hmatch mb23 (by simp [mb23, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb12, hb13, hb23, hab12, hab13, hab22, hab23, hab32, hab33, Ne.symm hvb2, Ne.symm hvb3, Ne.symm hb12, Ne.symm hb13, Ne.symm hb23, Ne.symm hab12, Ne.symm hab13, Ne.symm hab22, Ne.symm hab23, Ne.symm hab32, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb23, Ne.symm hu.1, Ne.symm hu.2.2.2.2.2.1, Ne.symm hu.2.2.2.2.2.2])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = mb1 := hmatch mb1 (by simp [mb1, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb12, hb13, hab11, hab21, hab31, Ne.symm hvb1, Ne.symm hb12, Ne.symm hb13, Ne.symm hab11, Ne.symm hab21, Ne.symm hab31]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb1, Ne.symm hu.1, Ne.symm hu.2.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = mb13 := hmatch mb13 (by simp [mb13, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb12, hb13, hb23, hab11, hab13, hab21, hab23, hab31, hab33, Ne.symm hvb1, Ne.symm hvb3, Ne.symm hb12, Ne.symm hb13, Ne.symm hb23, Ne.symm hab11, Ne.symm hab13, Ne.symm hab21, Ne.symm hab23, Ne.symm hab31, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb13, Ne.symm hu.1, Ne.symm hu.2.2.2.2.1, Ne.symm hu.2.2.2.2.2.2])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hs_eq : s = mb12 := hmatch mb12 (by simp [mb12, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb12, hb13, hb23, hab11, hab12, hab21, hab22, hab31, hab32, Ne.symm hvb1, Ne.symm hvb2, Ne.symm hb12, Ne.symm hb13, Ne.symm hb23, Ne.symm hab11, Ne.symm hab12, Ne.symm hab21, Ne.symm hab22, Ne.symm hab31, Ne.symm hab32]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb12, Ne.symm hu.1, Ne.symm hu.2.2.2.2.1, Ne.symm hu.2.2.2.2.2.1])
        rw [hs_eq]; dsimp only [M, L15, L13]; split_ifs <;> simp
      · have hn3 : 3 ≤ n := by omega
        have hs_eq : s = mb123 := hmatch mb123 (by simp [mb123, hva1, hva2, hva3, hvb1, hvb2, hvb3, hb12, hb13, hb23, hab11, hab12, hab13, hab21, hab22, hab23, hab31, hab32, hab33, Ne.symm hvb1, Ne.symm hvb2, Ne.symm hvb3, Ne.symm hb12, Ne.symm hb13, Ne.symm hb23, Ne.symm hab11, Ne.symm hab12, Ne.symm hab13, Ne.symm hab21, Ne.symm hab22, Ne.symm hab23, Ne.symm hab31, Ne.symm hab32, Ne.symm hab33]; omega)
          (fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [mb123, Ne.symm hu.1, Ne.symm hu.2.2.2.2.1, Ne.symm hu.2.2.2.2.2.1, Ne.symm hu.2.2.2.2.2.2])
        rw [hs_eq]; dsimp only [M, L15]; rw [ite_eq_left hn3]; simp
  -- Pairwise distinctness of the 15 `Finsupp`s (checked by evaluating at one of the 6 vertices `a1..b3`!):
  have hneq_fs : ∀ (f1 f2 : Vertex 4 →₀ ℕ), (∃ x, f1 x ≠ f2 x) → f1 ≠ f2 := fun _ _ ⟨x, hx⟩ h ↦ hx (congrArg (· x) h)
  -- Expand `∑ s ∈ M, monomial s (Phi.coeff s)` and match `phiZ3`!
  conv_lhs => rw [hPhi_eq_sum]
  unfold phiZ3
  have hm0_eq : C (Phi.coeff m0) * X vSZ ^ n = monomial m0 (Phi.coeff m0) := by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hm0_eq, h1, h1, h1, h2, h2, h2, h1, h1, h1, h2, h2, h2]
  -- Evaluate `M` by `by_cases h3n : 3 ≤ n`:
  have hdisj_all : ([m0, ma1, ma2, ma3, ma12, ma13, ma23, ma123, mb1, mb2, mb3, mb12, mb13, mb23, mb123] : List (Vertex 4 →₀ ℕ)).Nodup := by
    -- Injectivity of `s ↦ (s a1, s a2, s a3, s b1, s b2, s b3)` on the 15 elements!
    let sig : (Vertex 4 →₀ ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun f ↦ (f a1, f a2, f a3, f b1, f b2, f b3)
    refine List.Nodup.of_map sig ?_
    have hsigs : ([m0, ma1, ma2, ma3, ma12, ma13, ma23, ma123, mb1, mb2, mb3, mb12, mb13, mb23, mb123].map sig) =
        [(0,0,0,0,0,0), (1,0,0,0,0,0), (0,1,0,0,0,0), (0,0,1,0,0,0),
         (1,1,0,0,0,0), (1,0,1,0,0,0), (0,1,1,0,0,0), (1,1,1,0,0,0),
         (0,0,0,1,0,0), (0,0,0,0,1,0), (0,0,0,0,0,1),
         (0,0,0,1,1,0), (0,0,0,1,0,1), (0,0,0,0,1,1), (0,0,0,1,1,1)] := by
      simp [sig, m0, ma1, ma2, ma3, ma12, ma13, ma23, ma123, mb1, mb2, mb3, mb12, mb13, mb23, mb123,
        hva1, hva2, hva3, hvb1, hvb2, hvb3, ha12, ha13, ha23, hb12, hb13, hb23,
        hab11, hab12, hab13, hab21, hab22, hab23, hab31, hab32, hab33,
        Ne.symm hva1, Ne.symm hva2, Ne.symm hva3, Ne.symm hvb1, Ne.symm hvb2, Ne.symm hvb3,
        Ne.symm ha12, Ne.symm ha13, Ne.symm ha23, Ne.symm hb12, Ne.symm hb13, Ne.symm hb23,
        Ne.symm hab11, Ne.symm hab12, Ne.symm hab13, Ne.symm hab21, Ne.symm hab22, Ne.symm hab23,
        Ne.symm hab31, Ne.symm hab32, Ne.symm hab33]
    rw [hsigs]; decide
  have hsum_nodup : ∀ (l : List (Vertex 4 →₀ ℕ)) (f : (Vertex 4 →₀ ℕ) → MvPolynomial (Vertex 4) K),
      l.Nodup → (∑ s ∈ l.toFinset, f s) = (l.map f).sum := fun l f hnd ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : a ∉ l := (List.nodup_cons.mp hnd).1
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), List.map_cons, List.sum_cons,
          ih (List.nodup_cons.mp hnd).2]
  dsimp only [M]
  by_cases h3n : 3 ≤ n
  · rw [ite_eq_left h3n, ite_eq_left h3n, ite_eq_left h3n, h3, h3]
    rw [hsum_nodup L15 (fun s ↦ monomial s (Phi.coeff s)) hdisj_all]
    dsimp only [L15, m0, ma1, ma2, ma3, ma12, ma13, ma23, ma123, mb1, mb2, mb3, mb12, mb13, mb23, mb123]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  · rw [ite_eq_right h3n, ite_eq_right h3n, ite_eq_right h3n]
    have hnd13 : L13.Nodup := by
      have hsub : List.Sublist L13 L15 := by
        dsimp only [L13, L15]
        repeat (first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact List.Sublist.slnil)
      exact hdisj_all.sublist hsub
    rw [hsum_nodup L13 (fun s ↦ monomial s (Phi.coeff s)) hnd13]
    dsimp only [L13, m0, ma1, ma2, ma3, ma12, ma13, ma23, mb1, mb2, mb3, mb12, mb13, mb23]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- Evaluate `order2nSub1Poly P r i n` at any `e : Fin 26 → K`. -/
theorem eval_order2nSub1Poly (P : MvPolynomial (Vertex 4) K) (r : Fin 4 → K)
    (i : Fin 5) (n : ℕ) (e : Fin 26 → K) :
    eval e (order2nSub1Poly P r i n) =
      ∑ q : Fin 4,
        eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) i true)) (pderiv (lagW3 q) (phiPart P n)) *
          eval (lowAssign e (i.succAbove q)) (phiPart P n) := by
  unfold order2nSub1Poly lowerPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_mul, eval_eval₂, eval_eval₂]
  have hcomp : (eval e).comp (C : K →+* MvPolynomial (Fin 26) K) = RingHom.id K := by ext a; simp
  change eval₂ ((eval e).comp C) _ _ * eval₂ ((eval e).comp C) _ _ = _
  rw [hcomp]
  simp only [eval_up1Poly, eval_lowPolyMap]
  rfl

/-- Direct evaluation of `eval_order_2n_sub_1_eq_update_zero` in terms of `z1Val` and `lowAssign`! -/
theorem eval_ord2n1_diff_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {i₀ i₁ : Fin 5}
    (hagree : ∀ v, inSZ Z v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true)
    {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) i₀ = false) (hb1 : vtx5 (initBit idx) i₁ = false)
    (e : Fin 26 → K) :
    (eval e (order2nSub1Poly P r i₀ n) - eval e (order2nSub1Poly P r i₁ n)) -
      (eval (Function.update e idx 0) (order2nSub1Poly P r i₀ n) -
        eval (Function.update e idx 0) (order2nSub1Poly P r i₁ n)) = 0 := by
  have h := eval_order_2n_sub_1_eq_update_zero hP hc h0 hg hn2 hIH hagree hidx hb0 hb1 e
  rw [map_sub, map_sub] at h
  exact sub_eq_zero.mpr h

/-- Direct evaluation of `phiZ3`. -/
theorem eval_phiZ3 (g : Vertex 4 → K) (vSZ a1 a2 a3 b1 b2 b3 : Vertex 4) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    eval g (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      c0 * g vSZ ^ n
      + c1 * g a1 * g vSZ ^ (n - 1)
      + c2 * g a2 * g vSZ ^ (n - 1)
      + c3 * g a3 * g vSZ ^ (n - 1)
      + c12 * g a1 * g a2 * g vSZ ^ (n - 2)
      + c13 * g a1 * g a3 * g vSZ ^ (n - 2)
      + c23 * g a2 * g a3 * g vSZ ^ (n - 2)
      + (if 3 ≤ n then c123 * g a1 * g a2 * g a3 * g vSZ ^ (n - 3) else 0)
      + d1 * g b1 * g vSZ ^ (n - 1)
      + d2 * g b2 * g vSZ ^ (n - 1)
      + d3 * g b3 * g vSZ ^ (n - 1)
      + d12 * g b1 * g b2 * g vSZ ^ (n - 2)
      + d13 * g b1 * g b3 * g vSZ ^ (n - 2)
      + d23 * g b2 * g b3 * g vSZ ^ (n - 2)
      + (if 3 ≤ n then d123 * g b1 * g b2 * g b3 * g vSZ ^ (n - 3) else 0) := by
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;> simp [h3]

private theorem pderiv_term1 {v u vSZ : Vertex 4} (hv : v ≠ vSZ) (c : K) (k : ℕ) :
    pderiv v (C c * X u * X vSZ ^ k) =
      if u = v then C c * X vSZ ^ k else 0 := by
  rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_pow, pderiv_X_of_ne hv.symm,
      mul_zero, smul_zero, zero_add]
  by_cases huv : u = v
  · subst huv; rw [ite_eq_left rfl, pderiv_X_self, smul_eq_mul, mul_one]
  · rw [ite_eq_right huv, pderiv_X_of_ne huv, smul_eq_mul, mul_zero, mul_zero]

private theorem pderiv_term2 {v u1 u2 vSZ : Vertex 4} (hv : v ≠ vSZ) (h12 : u1 ≠ u2) (c : K) (k : ℕ) :
    pderiv v (C c * X u1 * X u2 * X vSZ ^ k) =
      if u1 = v then C c * X u2 * X vSZ ^ k
      else if u2 = v then C c * X u1 * X vSZ ^ k else 0 := by
  rw [mul_assoc (C c), mul_assoc (C c), pderiv_C_mul, Derivation.leibniz, Derivation.leibniz,
      pderiv_pow, pderiv_X_of_ne hv.symm]
  simp only [mul_zero, zero_mul, smul_zero, zero_add, smul_eq_mul]
  by_cases h1 : u1 = v
  · subst h1; rw [ite_eq_left rfl, pderiv_X_self, pderiv_X_of_ne h12.symm]; ring
  · rw [ite_eq_right h1, pderiv_X_of_ne h1]
    by_cases h2 : u2 = v
    · subst h2; rw [ite_eq_left rfl, pderiv_X_self]; ring
    · rw [ite_eq_right h2, pderiv_X_of_ne h2]; ring

private theorem pderiv_term3 {v u1 u2 u3 vSZ : Vertex 4} (hv : v ≠ vSZ)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (c : K) (k : ℕ) :
    pderiv v (C c * X u1 * X u2 * X u3 * X vSZ ^ k) =
      if u1 = v then C c * X u2 * X u3 * X vSZ ^ k
      else if u2 = v then C c * X u1 * X u3 * X vSZ ^ k
      else if u3 = v then C c * X u1 * X u2 * X vSZ ^ k else 0 := by
  rw [mul_assoc (C c), mul_assoc (C c), mul_assoc (C c), pderiv_C_mul,
      Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      pderiv_pow, pderiv_X_of_ne hv.symm]
  simp only [mul_zero, zero_mul, smul_zero, zero_add, smul_eq_mul]
  by_cases h1 : u1 = v
  · subst h1; rw [ite_eq_left rfl, pderiv_X_self, pderiv_X_of_ne h12.symm, pderiv_X_of_ne h13.symm]; ring
  · rw [ite_eq_right h1, pderiv_X_of_ne h1]
    by_cases h2 : u2 = v
    · subst h2; rw [ite_eq_left rfl, pderiv_X_self, pderiv_X_of_ne h23.symm]; ring
    · rw [ite_eq_right h2, pderiv_X_of_ne h2]
      by_cases h3 : u3 = v
      · subst h3; rw [ite_eq_left rfl, pderiv_X_self]; ring
      · rw [ite_eq_right h3, pderiv_X_of_ne h3]; ring

/-- Explicit partial derivatives of `phiZ3` at `a1, a2, a3, b1, b2, b3`. -/
theorem pderiv_a1_phiZ3 {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    pderiv a1 (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      C c1 * X vSZ ^ (n - 1) + C c12 * X a2 * X vSZ ^ (n - 2) + C c13 * X a3 * X vSZ ^ (n - 2) +
        (if 3 ≤ n then C c123 * X a2 * X a3 * X vSZ ^ (n - 3) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;>
    simp only [h3, ↓reduceIte, map_add, map_zero, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne hva1, pderiv_term1 hva1.symm, pderiv_term2 hva1.symm ha12,
      pderiv_term2 hva1.symm ha13, pderiv_term2 hva1.symm ha23,
      pderiv_term2 hva1.symm hb12, pderiv_term2 hva1.symm hb13, pderiv_term2 hva1.symm hb23,
      pderiv_term3 hva1.symm ha12 ha13 ha23, pderiv_term3 hva1.symm hb12 hb13 hb23,
      ha12.symm, ha13.symm, hab11.symm, hab12.symm, hab13.symm, mul_zero, zero_mul, add_zero, zero_add]

theorem pderiv_a2_phiZ3 {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    pderiv a2 (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      C c2 * X vSZ ^ (n - 1) + C c12 * X a1 * X vSZ ^ (n - 2) + C c23 * X a3 * X vSZ ^ (n - 2) +
        (if 3 ≤ n then C c123 * X a1 * X a3 * X vSZ ^ (n - 3) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;>
    simp only [h3, ↓reduceIte, map_add, map_zero, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne hva2, pderiv_term1 hva2.symm, pderiv_term2 hva2.symm ha12,
      pderiv_term2 hva2.symm ha13, pderiv_term2 hva2.symm ha23,
      pderiv_term2 hva2.symm hb12, pderiv_term2 hva2.symm hb13, pderiv_term2 hva2.symm hb23,
      pderiv_term3 hva2.symm ha12 ha13 ha23, pderiv_term3 hva2.symm hb12 hb13 hb23,
      ha12, ha23.symm, hab21.symm, hab22.symm, hab23.symm, mul_zero, zero_mul, add_zero, zero_add]

theorem pderiv_a3_phiZ3 {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    pderiv a3 (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      C c3 * X vSZ ^ (n - 1) + C c13 * X a1 * X vSZ ^ (n - 2) + C c23 * X a2 * X vSZ ^ (n - 2) +
        (if 3 ≤ n then C c123 * X a1 * X a2 * X vSZ ^ (n - 3) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;>
    simp only [h3, ↓reduceIte, map_add, map_zero, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne hva3, pderiv_term1 hva3.symm, pderiv_term2 hva3.symm ha12,
      pderiv_term2 hva3.symm ha13, pderiv_term2 hva3.symm ha23,
      pderiv_term2 hva3.symm hb12, pderiv_term2 hva3.symm hb13, pderiv_term2 hva3.symm hb23,
      pderiv_term3 hva3.symm ha12 ha13 ha23, pderiv_term3 hva3.symm hb12 hb13 hb23,
      ha13, ha23, hab31.symm, hab32.symm, hab33.symm, mul_zero, zero_mul, add_zero, zero_add]

theorem pderiv_b1_phiZ3 {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    pderiv b1 (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      C d1 * X vSZ ^ (n - 1) + C d12 * X b2 * X vSZ ^ (n - 2) + C d13 * X b3 * X vSZ ^ (n - 2) +
        (if 3 ≤ n then C d123 * X b2 * X b3 * X vSZ ^ (n - 3) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;>
    simp only [h3, ↓reduceIte, map_add, map_zero, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne hvb1, pderiv_term1 hvb1.symm, pderiv_term2 hvb1.symm ha12,
      pderiv_term2 hvb1.symm ha13, pderiv_term2 hvb1.symm ha23,
      pderiv_term2 hvb1.symm hb12, pderiv_term2 hvb1.symm hb13, pderiv_term2 hvb1.symm hb23,
      pderiv_term3 hvb1.symm ha12 ha13 ha23, pderiv_term3 hvb1.symm hb12 hb13 hb23,
      hab11, hab21, hab31, hb12.symm, hb13.symm, mul_zero, zero_mul, add_zero, zero_add]

theorem pderiv_b2_phiZ3 {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    pderiv b2 (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      C d2 * X vSZ ^ (n - 1) + C d12 * X b1 * X vSZ ^ (n - 2) + C d23 * X b3 * X vSZ ^ (n - 2) +
        (if 3 ≤ n then C d123 * X b1 * X b3 * X vSZ ^ (n - 3) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;>
    simp only [h3, ↓reduceIte, map_add, map_zero, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne hvb2, pderiv_term1 hvb2.symm, pderiv_term2 hvb2.symm ha12,
      pderiv_term2 hvb2.symm ha13, pderiv_term2 hvb2.symm ha23,
      pderiv_term2 hvb2.symm hb12, pderiv_term2 hvb2.symm hb13, pderiv_term2 hvb2.symm hb23,
      pderiv_term3 hvb2.symm ha12 ha13 ha23, pderiv_term3 hvb2.symm hb12 hb13 hb23,
      hab12, hab22, hab32, hb12, hb23.symm, mul_zero, zero_mul, add_zero, zero_add]

theorem pderiv_b3_phiZ3 {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    pderiv b3 (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123) =
      C d3 * X vSZ ^ (n - 1) + C d13 * X b1 * X vSZ ^ (n - 2) + C d23 * X b2 * X vSZ ^ (n - 2) +
        (if 3 ≤ n then C d123 * X b1 * X b2 * X vSZ ^ (n - 3) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, ⟨ha12, ha13, hab11, hab12, hab13⟩,
    ⟨ha23, hab21, hab22, hab23⟩, ⟨hab31, hab32, hab33⟩, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist
  unfold phiZ3
  by_cases h3 : 3 ≤ n <;>
    simp only [h3, ↓reduceIte, map_add, map_zero, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne hvb3, pderiv_term1 hvb3.symm, pderiv_term2 hvb3.symm ha12,
      pderiv_term2 hvb3.symm ha13, pderiv_term2 hvb3.symm ha23,
      pderiv_term2 hvb3.symm hb12, pderiv_term2 hvb3.symm hb13, pderiv_term2 hvb3.symm hb23,
      pderiv_term3 hvb3.symm ha12 ha13 ha23, pderiv_term3 hvb3.symm hb12 hb13 hb23,
      hab13, hab23, hab33, hb13, hb23, mul_zero, zero_mul, add_zero, zero_add]

private theorem eval_pderiv_vSZ_mon {vSZ : Vertex 4} (g : Vertex 4 → K)
    (Q : MvPolynomial (Vertex 4) K) (hQ : pderiv vSZ Q = 0) (k : ℕ) :
    eval g (pderiv vSZ (Q * X vSZ ^ k)) = eval g Q * ((k : K) * g vSZ ^ (k - 1)) := by
  rw [Derivation.leibniz, hQ, pderiv_pow, pderiv_X_self]
  simp [smul_eq_mul]

/-- Evaluation of `pderiv vSZ (phiZ3 ...)` at any `g : Vertex 4 → K`. -/
theorem eval_pderiv_vSZ_phiZ3 (g : Vertex 4 → K) {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) (n : ℕ)
    (c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 : K) :
    eval g (pderiv vSZ (phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123)) =
      c0 * ((n : K) * g vSZ ^ (n - 1))
      + (c1 * g a1 + d1 * g b1 + (c2 * g a2 + d2 * g b2) + (c3 * g a3 + d3 * g b3)) * (((n - 1 : ℕ) : K) * g vSZ ^ (n - 2))
      + (c12 * g a1 * g a2 + d12 * g b1 * g b2 + (c13 * g a1 * g a3 + d13 * g b1 * g b3) +
          (c23 * g a2 * g a3 + d23 * g b2 * g b3)) * (((n - 2 : ℕ) : K) * g vSZ ^ (n - 3))
      + (if 3 ≤ n then (c123 * g a1 * g a2 * g a3 + d123 * g b1 * g b2 * g b3) * (((n - 3 : ℕ) : K) * g vSZ ^ (n - 4)) else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hva1, hva2, hva3, hvb1, hvb2, hvb3⟩, _⟩ := hdist
  have h1 : ∀ (c : K) (u : Vertex 4), u ≠ vSZ → pderiv vSZ (C c * X u) = 0 := fun c u hu ↦ by
    rw [pderiv_C_mul, pderiv_X_of_ne hu, mul_zero]
  have h2 : ∀ (c : K) (u w : Vertex 4), u ≠ vSZ → w ≠ vSZ → pderiv vSZ (C c * X u * X w) = 0 := fun c u w hu hw ↦ by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_X_of_ne hu, pderiv_X_of_ne hw]; simp
  have h3 : ∀ (c : K) (u w z : Vertex 4), u ≠ vSZ → w ≠ vSZ → z ≠ vSZ → pderiv vSZ (C c * X u * X w * X z) = 0 :=
    fun c u w z hu hw hz ↦ by
      rw [mul_assoc (C c), mul_assoc (C c), pderiv_C_mul, Derivation.leibniz, Derivation.leibniz,
          pderiv_X_of_ne hu, pderiv_X_of_ne hw, pderiv_X_of_ne hz]; simp
  unfold phiZ3
  by_cases hn3 : 3 ≤ n
  · simp only [hn3, ↓reduceIte, map_add,
      eval_pderiv_vSZ_mon g (C c0) (by simp) n,
      eval_pderiv_vSZ_mon g _ (h1 _ _ hva1.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hva2.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hva3.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hvb1.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hvb2.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hvb3.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hva1.symm hva2.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hva1.symm hva3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hva2.symm hva3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hvb1.symm hvb2.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hvb1.symm hvb3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hvb2.symm hvb3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h3 _ _ _ _ hva1.symm hva2.symm hva3.symm) (n - 3),
      eval_pderiv_vSZ_mon g _ (h3 _ _ _ _ hvb1.symm hvb2.symm hvb3.symm) (n - 3),
      map_mul, eval_C, eval_X, show n - 1 - 1 = n - 2 by omega,
      show n - 2 - 1 = n - 3 by omega, show n - 3 - 1 = n - 4 by omega]
    ring
  · simp only [hn3, ↓reduceIte, map_add, map_zero,
      eval_pderiv_vSZ_mon g (C c0) (by simp) n,
      eval_pderiv_vSZ_mon g _ (h1 _ _ hva1.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hva2.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hva3.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hvb1.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hvb2.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h1 _ _ hvb3.symm) (n - 1),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hva1.symm hva2.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hva1.symm hva3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hva2.symm hva3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hvb1.symm hvb2.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hvb1.symm hvb3.symm) (n - 2),
      eval_pderiv_vSZ_mon g _ (h2 _ _ _ hvb2.symm hvb3.symm) (n - 2),
      map_mul, eval_C, eval_X, show n - 1 - 1 = n - 2 by omega,
      show n - 2 - 1 = n - 3 by omega]
    ring

/-- Universal pullback relation for `phiZ3`: extracting all 7 upper coefficients `d_A` from
`pderiv b_j Phi = C rp⁻¹ * eval₂ C f_j (pderiv a_j Phi)` via `{0, 1}` evaluations! -/
theorem phiZ3_pullback_coeffs {Phi : MvPolynomial (Vertex 4) K}
    {vSZ a1 a2 a3 b1 b2 b3 : Vertex 4}
    (hdist : ([vSZ, a1, a2, a3, b1, b2, b3] : List (Vertex 4)).Nodup) {n : ℕ}
    {c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123 rp : K}
    (hPhi : Phi = phiZ3 vSZ a1 a2 a3 b1 b2 b3 n c0 c1 c2 c3 c12 c13 c23 c123 d1 d2 d3 d12 d13 d23 d123)
    (f1 f2 f3 : Vertex 4 → MvPolynomial (Vertex 4) K)
    (hf1 : f1 vSZ = -C rp * X vSZ ∧ f1 a2 = X b2 ∧ f1 a3 = X b3)
    (hf2 : f2 vSZ = -C rp * X vSZ ∧ f2 a1 = X b1 ∧ f2 a3 = X b3)
    (hf3 : f3 vSZ = -C rp * X vSZ ∧ f3 a1 = X b1 ∧ f3 a2 = X b2)
    (hpb1 : pderiv b1 Phi = C rp⁻¹ * eval₂ C f1 (pderiv a1 Phi))
    (hpb2 : pderiv b2 Phi = C rp⁻¹ * eval₂ C f2 (pderiv a2 Phi))
    (hpb3 : pderiv b3 Phi = C rp⁻¹ * eval₂ C f3 (pderiv a3 Phi)) :
    d1 = rp⁻¹ * (-rp) ^ (n - 1) * c1 ∧
    d2 = rp⁻¹ * (-rp) ^ (n - 1) * c2 ∧
    d3 = rp⁻¹ * (-rp) ^ (n - 1) * c3 ∧
    d12 = rp⁻¹ * (-rp) ^ (n - 2) * c12 ∧
    d13 = rp⁻¹ * (-rp) ^ (n - 2) * c13 ∧
    d23 = rp⁻¹ * (-rp) ^ (n - 2) * c23 ∧
    (3 ≤ n → d123 = rp⁻¹ * (-rp) ^ (n - 3) * c123) := by
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist'
  obtain ⟨⟨_, _, _, hvb1, hvb2, hvb3⟩, _, _, _, ⟨hb12, hb13⟩, ⟨hb23, _⟩⟩ := hdist'
  rw [hPhi, pderiv_b1_phiZ3 hdist, pderiv_a1_phiZ3 hdist] at hpb1
  rw [hPhi, pderiv_b2_phiZ3 hdist, pderiv_a2_phiZ3 hdist] at hpb2
  rw [hPhi, pderiv_b3_phiZ3 hdist, pderiv_a3_phiZ3 hdist] at hpb3
  have hcomp : ∀ (g : Vertex 4 → K) (f : Vertex 4 → MvPolynomial (Vertex 4) K) (Q : MvPolynomial (Vertex 4) K),
      eval g (eval₂ C f Q) = eval (fun u ↦ eval g (f u)) Q := fun g f Q ↦ by
    rw [eval_eval₂]; congr 1; ext a; simp
  let ev (x1 x2 x3 : K) : Vertex 4 → K := fun v ↦
    if v = vSZ then 1 else if v = b1 then x1 else if v = b2 then x2 else if v = b3 then x3 else 0
  have hev_vSZ : ∀ x1 x2 x3, ev x1 x2 x3 vSZ = 1 := fun _ _ _ ↦ by simp [ev]
  have hev_b1 : ∀ x1 x2 x3, ev x1 x2 x3 b1 = x1 := fun _ _ _ ↦ by simp [ev, hvb1.symm]
  have hev_b2 : ∀ x1 x2 x3, ev x1 x2 x3 b2 = x2 := fun _ _ _ ↦ by simp [ev, hvb2.symm, hb12.symm]
  have hev_b3 : ∀ x1 x2 x3, ev x1 x2 x3 b3 = x3 := fun _ _ _ ↦ by simp [ev, hvb3.symm, hb13.symm, hb23.symm]
  have he1 : ∀ x2 x3,
      d1 + d12 * x2 + d13 * x3 + (if 3 ≤ n then d123 * x2 * x3 else 0) =
      rp⁻¹ * (c1 * (-rp) ^ (n - 1) + c12 * x2 * (-rp) ^ (n - 2) + c13 * x3 * (-rp) ^ (n - 2) +
        (if 3 ≤ n then c123 * x2 * x3 * (-rp) ^ (n - 3) else 0)) := fun x2 x3 ↦ by
    have h := congrArg (eval (ev 0 x2 x3)) hpb1
    rw [map_mul, eval_C, hcomp] at h
    by_cases h3 : 3 ≤ n <;>
      simpa [h3, hf1.1, hf1.2.1, hf1.2.2, hev_vSZ, hev_b1, hev_b2, hev_b3] using h
  have he2 : ∀ x1 x3,
      d2 + d12 * x1 + d23 * x3 + (if 3 ≤ n then d123 * x1 * x3 else 0) =
      rp⁻¹ * (c2 * (-rp) ^ (n - 1) + c12 * x1 * (-rp) ^ (n - 2) + c23 * x3 * (-rp) ^ (n - 2) +
        (if 3 ≤ n then c123 * x1 * x3 * (-rp) ^ (n - 3) else 0)) := fun x1 x3 ↦ by
    have h := congrArg (eval (ev x1 0 x3)) hpb2
    rw [map_mul, eval_C, hcomp] at h
    by_cases h3 : 3 ≤ n <;>
      simpa [h3, hf2.1, hf2.2.1, hf2.2.2, hev_vSZ, hev_b1, hev_b2, hev_b3] using h
  have he3 : d3 = rp⁻¹ * (c3 * (-rp) ^ (n - 1)) := by
    have h := congrArg (eval (ev 0 0 0)) hpb3
    rw [map_mul, eval_C, hcomp] at h
    by_cases h3 : 3 ≤ n <;>
      simpa [h3, hf3.1, hf3.2.1, hf3.2.2, hev_vSZ, hev_b1, hev_b2, hev_b3] using h
  have hd1 : d1 = rp⁻¹ * (-rp) ^ (n - 1) * c1 := by
    have := he1 0 0; simp only [mul_zero, zero_mul, add_zero, ite_self] at this; linear_combination this
  have hd2 : d2 = rp⁻¹ * (-rp) ^ (n - 1) * c2 := by
    have := he2 0 0; simp only [mul_zero, zero_mul, add_zero, ite_self] at this; linear_combination this
  have hd3 : d3 = rp⁻¹ * (-rp) ^ (n - 1) * c3 := by linear_combination he3
  have hd12 : d12 = rp⁻¹ * (-rp) ^ (n - 2) * c12 := by
    have := he1 1 0; simp only [mul_one, mul_zero, zero_mul, add_zero, ite_self] at this; linear_combination this - hd1
  have hd13 : d13 = rp⁻¹ * (-rp) ^ (n - 2) * c13 := by
    have := he1 0 1; simp only [mul_one, mul_zero, zero_mul, add_zero, ite_self] at this; linear_combination this - hd1
  have hd23 : d23 = rp⁻¹ * (-rp) ^ (n - 2) * c23 := by
    have := he2 0 1; simp only [mul_one, mul_zero, zero_mul, add_zero, ite_self] at this; linear_combination this - hd2
  refine ⟨hd1, hd2, hd3, hd12, hd13, hd23, fun h3 ↦ ?_⟩
  have := he1 1 1; simp only [h3, ↓reduceIte, mul_one] at this
  linear_combination this - hd1 - hd12 - hd13

/-- Helper for `(-rp) ^ (n - 1) = 1`: exact simplifications of `(-rp) ^ (n - 2)` and `(-rp) ^ (n - 3)`. -/
theorem pow_sub_two_of_neg_pow_eq_one {rp : K} (hrp : rp ≠ 0) {n : ℕ} (hn2 : 2 ≤ n)
    (h1 : (-rp) ^ (n - 1) = 1) : (-rp) ^ (n - 2) = -rp⁻¹ := by
  have hmul : (-rp) ^ (n - 2) * (-rp) = 1 := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega, h1]
  have hne : -rp ≠ 0 := neg_ne_zero.mpr hrp
  have := congrArg (· * (-rp)⁻¹) hmul
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one, one_mul, inv_neg] at this
  exact this

theorem pow_sub_three_of_neg_pow_eq_one {rp : K} (hrp : rp ≠ 0) {n : ℕ} (hn3 : 3 ≤ n)
    (h1 : (-rp) ^ (n - 1) = 1) : (-rp) ^ (n - 3) = rp⁻¹ ^ 2 := by
  have h2 := pow_sub_two_of_neg_pow_eq_one hrp (by omega) h1
  have hmul : (-rp) ^ (n - 3) * (-rp) = -rp⁻¹ := by
    rw [← pow_succ, show n - 3 + 1 = n - 2 by omega, h2]
  have hne : -rp ≠ 0 := neg_ne_zero.mpr hrp
  have := congrArg (· * (-rp)⁻¹) hmul
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one, inv_neg, mul_neg, neg_mul, neg_neg, ← sq] at this
  exact this

/-- Evaluation of `lowAssign e j (vtx b)` when `initIdxOpt (insertBit b j false) = some idx`. -/
theorem lowAssign_at_some (e : Fin 26 → K) (j : Fin 5) (b : Fin 16) (idx : Fin 26)
    (h : initIdxOpt (insertBit b j false) = some idx) :
    lowAssign e j (vtx b) = e idx := by
  unfold lowAssign; rw [vtxBit_vtx, h]

/-- `L1` formula when `segreGrad r` vanishes everywhere outside `{vtx bSZ, top4V}`. -/
theorem L1_singleSZ {r : Fin 4 → K} {bSZ : Fin 16} (hbSZ15 : bSZ ≠ 15)
    (hzero : ∀ b : Fin 16, b ≠ 15 → b ≠ bSZ → segreGrad r b = 0)
    (e : Fin 26 → K) (j : Fin 5) (idx : Fin 26)
    (hidx : initIdxOpt (insertBit bSZ j false) = some idx) :
    L1 r e j = -(segreGrad r bSZ * e idx) := by
  unfold L1
  congr 1
  rw [Finset.sum_eq_single bSZ]
  · rw [hidx]
  · intro b hb hne
    rw [hzero b (Finset.ne_of_mem_erase hb) hne, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨hbSZ15, Finset.mem_univ _⟩) hnot

/-- `up1Poly` at a `W_3` vertex (`insertBit b i true` has weight 4) when `segreGrad r` has single support `bSZ`. -/
theorem up1Poly_w4_singleSZ {r : Fin 4 → K} {bSZ : Fin 16} (hbSZ15 : bSZ ≠ 15)
    (hzero : ∀ b : Fin 16, b ≠ 15 → b ≠ bSZ → segreGrad r b = 0)
    (i : Fin 5) (b : Fin 16) (idx : Fin 26)
    (hnone : initIdxOpt (insertBit b i true) = none)
    (hne31 : insertBit b i true ≠ 31)
    (hidx : initIdxOpt (insertBit bSZ (missBit (insertBit b i true)) false) = some idx) :
    up1Poly r i (vtx b) = C (-segreGrad r bSZ) * X idx := by
  unfold up1Poly; dsimp only
  rw [vtxBit_vtx, hnone, ite_eq_right hne31]
  rw [Finset.sum_eq_single (vtx bSZ)]
  · rw [vtxBit_vtx]; unfold lowPolyMap; rw [vtxBit_vtx, hidx]; simp [neg_mul]
  · intro u hu hne
    have hu15 : vtxBit u ≠ 15 := fun h ↦ Finset.ne_of_mem_erase hu (by rw [← vtx_vtxBit u, h, vtx_top])
    have hub : vtxBit u ≠ bSZ := fun h ↦ hne (by rw [← vtx_vtxBit u, h])
    rw [hzero (vtxBit u) hu15 hub, map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨fun h ↦ hbSZ15 (by rw [← vtxBit_vtx bSZ, h, ← vtx_top, vtxBit_vtx]), Finset.mem_univ _⟩) hnot

/-- `up1Poly` at an initial-data vertex (`initIdxOpt (insertBit b i true) = some idx`). -/
theorem up1Poly_at_some (r : Fin 4 → K) (i : Fin 5) (b : Fin 16) (idx : Fin 26)
    (h : initIdxOpt (insertBit b i true) = some idx) :
    up1Poly r i (vtx b) = C (1 : K) * X idx := by
  unfold up1Poly; dsimp only; rw [vtxBit_vtx, h, map_one, one_mul]

/-- `pbMapC1` on an initial-data vertex (`up1Poly r p.succ (vtx b) = X idx`, `w_p = false`). -/
theorem pbMapC1_at_some (r : Fin 4 → K) (p : Fin 4) (b b' : Fin 16) (idx : Fin 26)
    (h : initIdxOpt (insertBit b p.succ true) = some idx)
    (hb : vtx5 (initBit idx) p.castSucc = false)
    (hrem : (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) = vtx b') :
    pbMapC1 r p (vtx b) = X (vtx b') := by
  unfold pbMapC1
  have hup : up1Poly r p.succ (vtx b) = X idx := by
    rw [up1Poly_at_some r p.succ b idx h, map_one, one_mul]
  rw [hup, eval₂_X, ite_eq_left hb, hrem]

/-- `pbMapC2` on an initial-data vertex (`up1Poly r p.castSucc (vtx b) = X idx`, `w_{p+1} = false`). -/
theorem pbMapC2_at_some (r : Fin 4 → K) (p : Fin 4) (b b' : Fin 16) (idx : Fin 26)
    (h : initIdxOpt (insertBit b p.castSucc true) = some idx)
    (hb : vtx5 (initBit idx) p.succ = false)
    (hrem : (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.succ.succAbove q)) = vtx b') :
    pbMapC2 r p (vtx b) = X (vtx b') := by
  unfold pbMapC2
  have hup : up1Poly r p.castSucc (vtx b) = X idx := by
    rw [up1Poly_at_some r p.castSucc b idx h, map_one, one_mul]
  rw [hup, eval₂_X, ite_eq_left hb, hrem]

/-- Shared 2-variable elimination lemma for `Z012` order-`(2n - 1)` pairs `(c5, c35)`, `(c6, c36)`, `(c56, c356)`. -/
theorem kill_pair_Z012 {rp x y : K} (hrp : rp ≠ 0)
    (hA : x * (x * rp - y) = 0)
    (hB1 : y * (y + x) = 0)
    (hB2 : rp = -1 → y = -x → x = 0) :
    x = 0 ∧ y = 0 := by
  rcases mul_eq_zero.mp hB1 with hy0 | hyx
  · rw [hy0, sub_zero] at hA
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp hA with h | h
      · exact h
      · exact (mul_eq_zero.mp h).resolve_right hrp
    exact ⟨hx0, hy0⟩
  · have hy_eq : y = -x := eq_neg_of_add_eq_zero_left hyx
    rw [hy_eq] at hA
    have hA' : x * x * (rp + 1) = 0 := by linear_combination hA
    rcases mul_eq_zero.mp hA' with hxx | hr1
    · have hx0 : x = 0 := mul_self_eq_zero.mp hxx
      exact ⟨hx0, by rw [hy_eq, hx0, neg_zero]⟩
    · have hrp1 : rp = -1 := eq_neg_of_add_eq_zero_left hr1
      have hx0 := hB2 hrp1 hy_eq
      exact ⟨hx0, by rw [hy_eq, hx0, neg_zero]⟩

end SharedZ3

/-! ## Orbit 7: `Z = {0, 1, 2}` (`r 0 = r 1 = r 2 = 0`, `r 3 ≠ 0`, `S_Z = {vtx 7}`) -/

section OrbitZ012

variable {K : Type*} [Field K]

abbrev Z012 : Finset (Fin 4) := {0, 1, 2}

set_option maxHeartbeats 1200000 in
theorem orbit_Z012_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 = 0) (hr1 : r 1 = 0) (hr2 : r 2 = 0) (hr3 : r 3 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z012 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z012 v → (phiPart P n).degreeOf v = 0 := by
  have hZ : ∀ k ∈ Z012, r k = 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hr0
    · rcases Finset.mem_insert.mp hk' with rfl | hk''
      · exact hr1
      · rw [Finset.mem_singleton.mp hk'']; exact hr2
  have hseg_zero : ∀ b : Fin 16, b ≠ 15 → b ≠ 7 → segreGrad r b = 0 := fun b hb15 hb7 ↦ by
    fin_cases b <;>
      simp_all [segreGrad_0, segreGrad_1, segreGrad_2, segreGrad_3, segreGrad_4, segreGrad_5,
        segreGrad_6, segreGrad_7, segreGrad_8, segreGrad_9, segreGrad_10, segreGrad_11,
        segreGrad_12, segreGrad_13, segreGrad_14]
  have hseg7 : segreGrad r 7 = r 3 := segreGrad_7 r
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z012 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: `C4 (p = 3)` restricts `pderiv v Phi` (`v ∈ {0, 1, 2, 4, 3, 5, 6}`) to `{vtx 0..7}`!
  have hC4_0 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 0) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 0) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at h
  have hC4_1 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 1) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 1) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((3 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at h
  have hC4_2 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 2) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 2) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((3 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide] at h
  have hC4_4 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 4) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 4) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((3 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide] at h
  have hC4_3 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 3) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 3) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 3) ((3 : Fin 4).castSucc.succAbove q)) = vtx 3 by decide] at h
  have hC4_5 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 5) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 5) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((3 : Fin 4).castSucc.succAbove q)) = vtx 5 by decide] at h
  have hC4_6 : ∀ u : Vertex 4, u 3 = true → (pderiv (vtx 6) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 6) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 6) ((3 : Fin 4).castSucc.succAbove q)) = vtx 6 by decide] at h
  -- Step 2: Kill `pderiv (vtx 0/1/2/4) Phi = 0` via `U_3` injectivity (`eq_zero_of_eval₂_up1Poly_eq_zero_scaled`)!
  let S_low : Finset (Vertex 4) := {vtx 0, vtx 1, vtx 2, vtx 3, vtx 4, vtx 5, vtx 6, vtx 7}
  let fU3 : Vertex 4 → Fin 26 := fun u ↦
    match (vtxBit u).1 with
    | 0 => 8 | 1 => 9 | 2 => 10 | 3 => 11 | 4 => 12 | 5 => 13 | 6 => 14 | 7 => 7 | _ => 0
  let scU3 : Vertex 4 → K := fun u ↦ if u = vtx 7 then -r 3 else 1
  have hkill_U3 : ∀ (Q : MvPolynomial (Vertex 4) K),
      (∀ u : Vertex 4, u 3 = true → Q.degreeOf u = 0) →
      eval₂ C (up1Poly r 3) Q = 0 → Q = 0 := fun Q hQ hze ↦ by
    refine eq_zero_of_eval₂_up1Poly_eq_zero_scaled (S := S_low) (f := fU3) (sc := scU3) ?_ ?_ ?_ ?_ hze
    · intro u hu
      have hu3 : u 3 = true := by
        have h : ∀ b : Fin 16, vtx b ∉ S_low → vtx b 3 = true := by decide
        have := h (vtxBit u) (by rwa [vtx_vtxBit])
        rwa [vtx_vtxBit] at this
      exact hQ u hu3
    · intro u1 hu1 u2 hu2 heq
      have hall : ∀ b1 b2 : Fin 16, vtx b1 ∈ S_low → vtx b2 ∈ S_low → fU3 (vtx b1) = fU3 (vtx b2) → b1 = b2 := by decide
      rw [← vtx_vtxBit u1, ← vtx_vtxBit u2]
      exact congrArg vtx (hall (vtxBit u1) (vtxBit u2) (by rwa [vtx_vtxBit]) (by rwa [vtx_vtxBit])
        (by rwa [vtx_vtxBit, vtx_vtxBit]))
    · intro u hu
      by_cases h7 : u = vtx 7
      · simp [scU3, h7, hr3]
      · simp [scU3, h7]
    · intro u hu
      have hb_cases : vtxBit u = 0 ∨ vtxBit u = 1 ∨ vtxBit u = 2 ∨ vtxBit u = 3 ∨
          vtxBit u = 4 ∨ vtxBit u = 5 ∨ vtxBit u = 6 ∨ vtxBit u = 7 := by
        have : ∀ b : Fin 16, vtx b ∈ S_low → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by decide
        exact this (vtxBit u) (by rwa [vtx_vtxBit])
      rcases hb_cases with hb | hb | hb | hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 0 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 0 8 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 1 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 1 9 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 2 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 2 10 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 3 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 3 11 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 4 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 4 12 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 5 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 5 13 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, show (vtx 6 ≠ vtx 7) by decide, ↓reduceIte]
        exact up1Poly_at_some r 3 6 14 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU3, scU3, vtxBit_vtx, ↓reduceIte, ← hseg7]
        exact up1Poly_w4_singleSZ (by decide) hseg_zero 3 7 7 (by decide) (by decide) (by decide)
  have hd0 : pderiv (vtx 0) Phi = 0 := hkill_U3 _ hC4_0 (by
    have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 2) (by decide) (idx := 8) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).succ.succAbove q)) = vtx 0 by decide] at h)
  have hd1 : pderiv (vtx 1) Phi = 0 := hkill_U3 _ hC4_1 (by
    have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 2) (by decide) (idx := 9) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 4).succ.succAbove q)) = vtx 1 by decide] at h)
  have hd2 : pderiv (vtx 2) Phi = 0 := hkill_U3 _ hC4_2 (by
    have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 2) (by decide) (idx := 10) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 10) ((2 : Fin 4).succ.succAbove q)) = vtx 2 by decide] at h)
  have hd4 : pderiv (vtx 4) Phi = 0 := by
    have hU2 : eval₂ C (up1Poly r 2) (pderiv (vtx 4) Phi) = 0 := by
      have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 1) (by decide) (idx := 12) (by decide) (by decide) (by decide)
      rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).succ.succAbove q)) = vtx 4 by decide] at h
    have h23 := congrArg (pderiv (12 : Fin 26)) (phiPart_adj_eq hP hc h0 hg (by omega) hIH (k := 2) (by decide))
    rw [show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide] at h23
    change pderiv 12 (eval₂ C (up1Poly r 2) Phi) = pderiv 12 (eval₂ C (up1Poly r 3) Phi) at h23
    rw [pderiv_eval₂_up1Poly_unused_true hZ Phi 2 (by decide) (by decide),
        pderiv_eval₂_up1Poly_unused_true hZ Phi 3 (by decide) (by decide),
        show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((2 : Fin 5).succAbove q)) = vtx 4 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((3 : Fin 5).succAbove q)) = vtx 4 by decide, hU2] at h23
    exact hkill_U3 _ hC4_4 h23.symm
  -- Step 3: `pullback_C1 (p = 3)` kills `pderiv (vtx 8/9/10/12) Phi = 0`!
  have hd8 : pderiv (vtx 8) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).succ.succAbove q)) = vtx 0 by decide, hd0] at h
    simpa using h
  have hd9 : pderiv (vtx 9) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 16) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).succ.succAbove q)) = vtx 1 by decide, hd1] at h
    simpa using h
  have hd10 : pderiv (vtx 10) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 17) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 4).succ.succAbove q)) = vtx 2 by decide, hd2] at h
    simpa using h
  have hd12 : pderiv (vtx 12) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((3 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((3 : Fin 4).succ.succAbove q)) = vtx 4 by decide, hd4] at h
    simpa using h
  -- Step 4: Decompose `Phi` via `decomp_Z3_split`!
  have hdist : ([vtx 7, vtx 3, vtx 5, vtx 6, vtx 11, vtx 13, vtx 14] : List (Vertex 4)).Nodup := by decide
  obtain ⟨c0, c3, c5, c6, c35, c36, c56, c356, d3, d5, d6, d35, d36, d56, d356, hPhi⟩ :=
    decomp_Z3_split hn2 (isHomogeneous_phiPart P n) hdist
      (fun u hu ↦ by
        have h : ∀ b : Fin 16, vtx b ∉ ({vtx 7, vtx 3, vtx 5, vtx 6, vtx 11, vtx 13, vtx 14} : Finset (Vertex 4)) →
            b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 12 ∨ b = 15 := by decide
        rcases h (vtxBit u) (by rwa [vtx_vtxBit]) with hb | hb | hb | hb | hb | hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd0
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd1
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd2
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd4
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd8
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd9
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd10
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd12
        · rw [← vtx_vtxBit u, hb, vtx_top]; exact hPhi_top)
      (fun u hu ↦ hPhi_ma u (by
        have h : ∀ b : Fin 16, vtx b ∈ ({vtx 3, vtx 5, vtx 6, vtx 11, vtx 13, vtx 14} : Finset (Vertex 4)) → ¬inSZ Z012 (vtx b) := by decide
        exact h (vtxBit u) (by rwa [vtx_vtxBit]) |> fun hh ↦ by rwa [vtx_vtxBit] at hh))
      (fun u hu w hw ↦ by
        have hw3 : w 3 = true := by
          have h : ∀ b : Fin 16, vtx b ∈ ({vtx 11, vtx 13, vtx 14} : Finset (Vertex 4)) → vtx b 3 = true := by decide
          have := h (vtxBit w) (by rwa [vtx_vtxBit]); rwa [vtx_vtxBit] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hC4_3 w hw3
        · exact hC4_5 w hw3
        · exact hC4_6 w hw3)
  change Phi = _ at hPhi
  -- Step 5: `pullback_C1 (p = 3)` relates `d_A` to `c_A`!
  have hpb_7 : pbMapC1 r 3 (vtx 7) = -C (r 3) * X (vtx 7) := by
    unfold pbMapC1
    rw [show (3 : Fin 4).succ = 4 by decide,
        up1Poly_w4_singleSZ (by decide) hseg_zero 4 7 7 (by decide) (by decide) (by decide),
        hseg7, eval₂_mul, eval₂_C, eval₂_X, ite_eq_left (by decide : vtx5 (initBit 7) (3 : Fin 4).castSucc = false),
        show (fun q : Fin 4 ↦ vtx5 (initBit 7) ((3 : Fin 4).castSucc.succAbove q)) = vtx 7 by decide, map_neg]
  have hpb_3 : pbMapC1 r 3 (vtx 3) = X (vtx 11) := pbMapC1_at_some r 3 3 11 18 (by decide) (by decide) (by decide)
  have hpb_5 : pbMapC1 r 3 (vtx 5) = X (vtx 13) := pbMapC1_at_some r 3 5 13 20 (by decide) (by decide) (by decide)
  have hpb_6 : pbMapC1 r 3 (vtx 6) = X (vtx 14) := pbMapC1_at_some r 3 6 14 21 (by decide) (by decide) (by decide)
  have hpb11 : pderiv (vtx 11) Phi = C (r 3)⁻¹ * eval₂ C (pbMapC1 r 3) (pderiv (vtx 3) Phi) := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 18) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 4).castSucc.succAbove q)) = vtx 11 by decide,
         show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 4).succ.succAbove q)) = vtx 3 by decide] at h
  have hpb13 : pderiv (vtx 13) Phi = C (r 3)⁻¹ * eval₂ C (pbMapC1 r 3) (pderiv (vtx 5) Phi) := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 20) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 20) ((3 : Fin 4).castSucc.succAbove q)) = vtx 13 by decide,
         show (fun q : Fin 4 ↦ vtx5 (initBit 20) ((3 : Fin 4).succ.succAbove q)) = vtx 5 by decide] at h
  have hpb14 : pderiv (vtx 14) Phi = C (r 3)⁻¹ * eval₂ C (pbMapC1 r 3) (pderiv (vtx 6) Phi) := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 21) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 21) ((3 : Fin 4).castSucc.succAbove q)) = vtx 14 by decide,
         show (fun q : Fin 4 ↦ vtx5 (initBit 21) ((3 : Fin 4).succ.succAbove q)) = vtx 6 by decide] at h
  obtain ⟨hd3_eq, hd5_eq, hd6_eq, hd35_eq, hd36_eq, hd56_eq, hd356_eq⟩ :=
    phiZ3_pullback_coeffs hdist hPhi (pbMapC1 r 3) (pbMapC1 r 3) (pbMapC1 r 3)
      ⟨hpb_7, hpb_5, hpb_6⟩ ⟨hpb_7, hpb_3, hpb_6⟩ ⟨hpb_7, hpb_3, hpb_5⟩ hpb11 hpb13 hpb14
  -- Helper: `L1` and `z1Val` closed forms on `U_0, U_1, U_2, U_3` for ANY `e : Fin 26 → K`!
  have hL1_0 : ∀ e, L1 r e 0 = -(r 3 * e 14) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 0 14 (by decide), hseg7]
  have hL1_1 : ∀ e, L1 r e 1 = -(r 3 * e 13) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 1 13 (by decide), hseg7]
  have hL1_2 : ∀ e, L1 r e 2 = -(r 3 * e 11) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 2 11 (by decide), hseg7]
  have hL1_3 : ∀ e, L1 r e 3 = -(r 3 * e 7) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 3 7 (by decide), hseg7]
  have hL1_4 : ∀ e, L1 r e 4 = -(r 3 * e 7) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 4 7 (by decide), hseg7]
  -- Closed-form evaluation of `Phi` on `U_i` (`i ∈ {0, 1, 2, 3}`):
  -- For ANY `e` and `(x3, x5, x6)`, if `z(7) = -r3 * e 7`, `z(3) = x3`, `z(5) = x5`, `z(6) = x6`,
  -- `z(11) = -r3 * x3`, `z(13) = -r3 * x5`, `z(14) = -r3 * x6`, then:
  have heval_up_gen : ∀ (g : Vertex 4 → K) (x7 x3 x5 x6 : K),
      g (vtx 7) = -(r 3 * x7) → g (vtx 3) = x3 → g (vtx 5) = x5 → g (vtx 6) = x6 →
      g (vtx 11) = -(r 3 * x3) → g (vtx 13) = -(r 3 * x5) → g (vtx 14) = -(r 3 * x6) →
      eval g Phi =
        c0 * (-(r 3 * x7)) ^ n +
        (1 - (-r 3) ^ (n - 1)) * (
          c3 * x3 * (-(r 3 * x7)) ^ (n - 1) +
          c5 * x5 * (-(r 3 * x7)) ^ (n - 1) +
          c6 * x6 * (-(r 3 * x7)) ^ (n - 1) +
          c35 * x3 * x5 * (-(r 3 * x7)) ^ (n - 2) +
          c36 * x3 * x6 * (-(r 3 * x7)) ^ (n - 2) +
          c56 * x5 * x6 * (-(r 3 * x7)) ^ (n - 2) +
          (if 3 ≤ n then c356 * x3 * x5 * x6 * (-(r 3 * x7)) ^ (n - 3) else 0)) := by
    intro g x7 x3 x5 x6 hg7 hg3 hg5 hg6 hg11 hg13 hg14
    rw [hPhi, eval_phiZ3, hg7, hg3, hg5, hg6, hg11, hg13, hg14,
        hd3_eq, hd5_eq, hd6_eq, hd35_eq, hd36_eq, hd56_eq]
    have hp1 : (r 3)⁻¹ * (-r 3) ^ (n - 1) * (-r 3) = -(-r 3) ^ (n - 1) := by field_simp [hr3]
    have hp2 : (r 3)⁻¹ * (-r 3) ^ (n - 2) * (-r 3) ^ 2 = -(-r 3) ^ (n - 1) := by
      have hstep : (-r 3) ^ (n - 2) * (-r 3) = (-r 3) ^ (n - 1) := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
      calc (r 3)⁻¹ * (-r 3) ^ (n - 2) * (-r 3) ^ 2
          = (r 3)⁻¹ * ((-r 3) ^ (n - 2) * (-r 3)) * (-r 3) := by ring
        _ = (r 3)⁻¹ * (-r 3) ^ (n - 1) * (-r 3) := by rw [hstep]
        _ = -(-r 3) ^ (n - 1) := hp1
    by_cases h3 : 3 ≤ n
    · simp only [h3, ↓reduceIte, hd356_eq h3]
      have hp3 : (r 3)⁻¹ * (-r 3) ^ (n - 3) * (-r 3) ^ 3 = -(-r 3) ^ (n - 1) := by
        have hstep : (-r 3) ^ (n - 3) * (-r 3) ^ 2 = (-r 3) ^ (n - 1) := by
          rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
        calc (r 3)⁻¹ * (-r 3) ^ (n - 3) * (-r 3) ^ 3
            = (r 3)⁻¹ * ((-r 3) ^ (n - 3) * (-r 3) ^ 2) * (-r 3) := by ring
          _ = (r 3)⁻¹ * (-r 3) ^ (n - 1) * (-r 3) := by rw [hstep]
          _ = -(-r 3) ^ (n - 1) := hp1
      have ha1 : ∀ u : K, (r 3)⁻¹ * (-r 3) ^ (n - 1) * u * -(r 3 * x3) = -(-r 3) ^ (n - 1) * (u * x3) := fun u ↦ by
        linear_combination u * x3 * hp1
      have ha2 : ∀ u : K, (r 3)⁻¹ * (-r 3) ^ (n - 1) * u * -(r 3 * x5) = -(-r 3) ^ (n - 1) * (u * x5) := fun u ↦ by
        linear_combination u * x5 * hp1
      have ha3 : ∀ u : K, (r 3)⁻¹ * (-r 3) ^ (n - 1) * u * -(r 3 * x6) = -(-r 3) ^ (n - 1) * (u * x6) := fun u ↦ by
        linear_combination u * x6 * hp1
      have hb1 : ∀ u y1 y2 : K, (r 3)⁻¹ * (-r 3) ^ (n - 2) * u * -(r 3 * y1) * -(r 3 * y2) =
          -(-r 3) ^ (n - 1) * (u * y1 * y2) := fun u y1 y2 ↦ by linear_combination u * y1 * y2 * hp2
      have hc1 : ∀ u y1 y2 y3 : K, (r 3)⁻¹ * (-r 3) ^ (n - 3) * u * -(r 3 * y1) * -(r 3 * y2) * -(r 3 * y3) =
          -(-r 3) ^ (n - 1) * (u * y1 * y2 * y3) := fun u y1 y2 y3 ↦ by linear_combination u * y1 * y2 * y3 * hp3
      rw [ha1 c3, ha2 c5, ha3 c6, hb1 c35 x3 x5, hb1 c36 x3 x6, hb1 c56 x5 x6, hc1 c356 x3 x5 x6]
      ring
    · simp only [h3, ↓reduceIte]
      have ha1 : ∀ u : K, (r 3)⁻¹ * (-r 3) ^ (n - 1) * u * -(r 3 * x3) = -(-r 3) ^ (n - 1) * (u * x3) := fun u ↦ by
        linear_combination u * x3 * hp1
      have ha2 : ∀ u : K, (r 3)⁻¹ * (-r 3) ^ (n - 1) * u * -(r 3 * x5) = -(-r 3) ^ (n - 1) * (u * x5) := fun u ↦ by
        linear_combination u * x5 * hp1
      have ha3 : ∀ u : K, (r 3)⁻¹ * (-r 3) ^ (n - 1) * u * -(r 3 * x6) = -(-r 3) ^ (n - 1) * (u * x6) := fun u ↦ by
        linear_combination u * x6 * hp1
      have hb1 : ∀ u y1 y2 : K, (r 3)⁻¹ * (-r 3) ^ (n - 2) * u * -(r 3 * y1) * -(r 3 * y2) =
          -(-r 3) ^ (n - 1) * (u * y1 * y2) := fun u y1 y2 ↦ by linear_combination u * y1 * y2 * hp2
      rw [ha1 c3, ha2 c5, ha3 c6, hb1 c35 x3 x5, hb1 c36 x3 x6, hb1 c56 x5 x6]
      ring
  -- Helper: evaluate `phiPart_adj_eq` at any `k ∈ Z012` and any `e : Fin 26 → K`:
  have hadj : ∀ (k : Fin 4), k ∈ Z012 → ∀ (e : Fin 26 → K),
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) Phi =
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) Phi := fun k hk e ↦ by
    have h := congrArg (eval e) (phiPart_adj_eq hP hc h0 hg (by omega) hIH hk)
    rw [eval_eval₂, eval_eval₂] at h
    have hcomp : (eval e).comp (C : K →+* MvPolynomial (Fin 26) K) = RingHom.id K := by ext a; simp
    change eval₂ ((eval e).comp C) _ Phi = eval₂ ((eval e).comp C) _ Phi at h
    rw [hcomp] at h
    simp only [eval_up1Poly] at h
    exact h
  -- Exact `U_0, U_1, U_2, U_3` evaluations for ANY `e : Fin 26 → K`:
  have hU0 : ∀ e : Fin 26 → K,
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) 0 true)) Phi =
        c0 * (-(r 3 * e 7)) ^ n + (1 - (-r 3) ^ (n - 1)) * (
          c3 * e 7 * (-(r 3 * e 7)) ^ (n - 1) + c5 * e 11 * (-(r 3 * e 7)) ^ (n - 1) + c6 * e 13 * (-(r 3 * e 7)) ^ (n - 1) +
          c35 * e 7 * e 11 * (-(r 3 * e 7)) ^ (n - 2) + c36 * e 7 * e 13 * (-(r 3 * e 7)) ^ (n - 2) +
          c56 * e 11 * e 13 * (-(r 3 * e 7)) ^ (n - 2) + (if 3 ≤ n then c356 * e 7 * e 11 * e 13 * (-(r 3 * e 7)) ^ (n - 3) else 0)) := fun e ↦
    heval_up_gen _ (e 7) (e 7) (e 11) (e 13)
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 7 0 4 (by decide), hL1_4])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 3 0 7 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 5 0 11 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 6 0 13 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 11 0 3 (by decide), hL1_3])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 13 0 2 (by decide), hL1_2])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 14 0 1 (by decide), hL1_1])
  have hU1 : ∀ e : Fin 26 → K,
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) 1 true)) Phi =
        c0 * (-(r 3 * e 7)) ^ n + (1 - (-r 3) ^ (n - 1)) * (
          c3 * e 7 * (-(r 3 * e 7)) ^ (n - 1) + c5 * e 11 * (-(r 3 * e 7)) ^ (n - 1) + c6 * e 14 * (-(r 3 * e 7)) ^ (n - 1) +
          c35 * e 7 * e 11 * (-(r 3 * e 7)) ^ (n - 2) + c36 * e 7 * e 14 * (-(r 3 * e 7)) ^ (n - 2) +
          c56 * e 11 * e 14 * (-(r 3 * e 7)) ^ (n - 2) + (if 3 ≤ n then c356 * e 7 * e 11 * e 14 * (-(r 3 * e 7)) ^ (n - 3) else 0)) := fun e ↦
    heval_up_gen _ (e 7) (e 7) (e 11) (e 14)
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 7 1 4 (by decide), hL1_4])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 3 1 7 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 5 1 11 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 6 1 14 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 11 1 3 (by decide), hL1_3])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 13 1 2 (by decide), hL1_2])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 14 1 0 (by decide), hL1_0])
  have hU2 : ∀ e : Fin 26 → K,
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) 2 true)) Phi =
        c0 * (-(r 3 * e 7)) ^ n + (1 - (-r 3) ^ (n - 1)) * (
          c3 * e 7 * (-(r 3 * e 7)) ^ (n - 1) + c5 * e 13 * (-(r 3 * e 7)) ^ (n - 1) + c6 * e 14 * (-(r 3 * e 7)) ^ (n - 1) +
          c35 * e 7 * e 13 * (-(r 3 * e 7)) ^ (n - 2) + c36 * e 7 * e 14 * (-(r 3 * e 7)) ^ (n - 2) +
          c56 * e 13 * e 14 * (-(r 3 * e 7)) ^ (n - 2) + (if 3 ≤ n then c356 * e 7 * e 13 * e 14 * (-(r 3 * e 7)) ^ (n - 3) else 0)) := fun e ↦
    heval_up_gen _ (e 7) (e 7) (e 13) (e 14)
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 7 2 4 (by decide), hL1_4])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 3 2 7 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 5 2 13 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 6 2 14 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 11 2 3 (by decide), hL1_3])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 13 2 1 (by decide), hL1_1])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 14 2 0 (by decide), hL1_0])
  have hU3 : ∀ e : Fin 26 → K,
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) 3 true)) Phi =
        c0 * (-(r 3 * e 7)) ^ n + (1 - (-r 3) ^ (n - 1)) * (
          c3 * e 11 * (-(r 3 * e 7)) ^ (n - 1) + c5 * e 13 * (-(r 3 * e 7)) ^ (n - 1) + c6 * e 14 * (-(r 3 * e 7)) ^ (n - 1) +
          c35 * e 11 * e 13 * (-(r 3 * e 7)) ^ (n - 2) + c36 * e 11 * e 14 * (-(r 3 * e 7)) ^ (n - 2) +
          c56 * e 13 * e 14 * (-(r 3 * e 7)) ^ (n - 2) + (if 3 ≤ n then c356 * e 11 * e 13 * e 14 * (-(r 3 * e 7)) ^ (n - 3) else 0)) := fun e ↦
    heval_up_gen _ (e 7) (e 11) (e 13) (e 14)
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 7 3 4 (by decide), hL1_4])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 3 3 11 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 5 3 13 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e 6 3 14 (by decide)])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 11 3 2 (by decide), hL1_2])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 13 3 1 (by decide), hL1_1])
      (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e 14 3 0 (by decide), hL1_0])
  -- Prove all 7 `c_A = 0` (split `(-r 3) ^ (n - 1) ≠ 1` vs `= 1`)!
  have hall_c0 : c3 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c35 = 0 ∧ c36 = 0 ∧ c56 = 0 ∧ (3 ≤ n → c356 = 0) := by
    by_cases hsign : (-r 3) ^ (n - 1) = 1
    · -- Case 2: `(-r 3) ^ (n - 1) = 1` → Order-`(2n - 1)` engine kills all 7 `c_A`!
      have hd3_s : d3 = (r 3)⁻¹ * c3 := by rw [hd3_eq, hsign, mul_one]
      have hd5_s : d5 = (r 3)⁻¹ * c5 := by rw [hd5_eq, hsign, mul_one]
      have hd6_s : d6 = (r 3)⁻¹ * c6 := by rw [hd6_eq, hsign, mul_one]
      have hpow2 : (-r 3) ^ (n - 2) = -(r 3)⁻¹ := pow_sub_two_of_neg_pow_eq_one hr3 hn2 hsign
      have hd35_s : d35 = -(r 3)⁻¹ ^ 2 * c35 := by rw [hd35_eq, hpow2]; ring
      have hd36_s : d36 = -(r 3)⁻¹ ^ 2 * c36 := by rw [hd36_eq, hpow2]; ring
      have hd56_s : d56 = -(r 3)⁻¹ ^ 2 * c56 := by rw [hd56_eq, hpow2]; ring
      have hd356_s : 3 ≤ n → d356 = (r 3)⁻¹ ^ 3 * c356 := fun h3 ↦ by
        rw [hd356_eq h3, pow_sub_three_of_neg_pow_eq_one hr3 h3 hsign]; ring
      -- `q = 3` (`lagW3 3 = vtx 7`) has IDENTICAL `eval (z1 U_i) (pderiv (vtx 7) Phi)` across `i ∈ {0, 1, 2, 3}`!
      have hpd7_eq : ∀ (g : Vertex 4 → K) (x7 x3 x5 x6 : K),
          g (vtx 7) = -(r 3 * x7) → g (vtx 3) = x3 → g (vtx 5) = x5 → g (vtx 6) = x6 →
          g (vtx 11) = -(r 3 * x3) → g (vtx 13) = -(r 3 * x5) → g (vtx 14) = -(r 3 * x6) →
          eval g (pderiv (vtx 7) Phi) = c0 * ((n : K) * (-(r 3 * x7)) ^ (n - 1)) := by
        intro g x7 x3 x5 x6 hg7 hg3 hg5 hg6 hg11 hg13 hg14
        rw [hPhi, eval_pderiv_vSZ_phiZ3 g hdist n, hg7, hg3, hg5, hg6, hg11, hg13, hg14,
            hd3_s, hd5_s, hd6_s, hd35_s, hd36_s, hd56_s]
        by_cases h3 : 3 ≤ n
        · rw [ite_eq_left h3, hd356_s h3]; field_simp [hr3]; ring
        · rw [ite_eq_right h3]; field_simp [hr3]; ring
      -- Exact formula for `eval e (order2nSub1Poly P r i n)` minus its `q = 3` term!
      -- Even simpler: compute `eval e (order2nSub1Poly P r i₀ n) - eval e (order2nSub1Poly P r i₁ n)` directly
      -- for any `i₀, i₁ ∈ {0, 1, 2, 3}` (where `q = 3` cancels identically since `i.succAbove 3 = 4`!)
      have hord_diff : ∀ (i₀ i₁ : Fin 5), i₀.1 < 4 → i₁.1 < 4 →
          ∀ (idx : Fin 26), isUsedIdx Z012 idx = false →
          vtx5 (initBit idx) i₀ = false → vtx5 (initBit idx) i₁ = false →
          ∀ (e : Fin 26 → K),
          let term (i : Fin 5) (e' : Fin 26 → K) : K :=
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) i true)) (pderiv (vtx 14) Phi) * eval (lowAssign e' (i.succAbove 0)) Phi +
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) i true)) (pderiv (vtx 13) Phi) * eval (lowAssign e' (i.succAbove 1)) Phi +
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) i true)) (pderiv (vtx 11) Phi) * eval (lowAssign e' (i.succAbove 2)) Phi
          (term i₀ e - term i₁ e) - (term i₀ (Function.update e idx 0) - term i₁ (Function.update e idx 0)) = 0 := by
        intro i₀ i₁ hi₀ hi₁ idx hidx hb0 hb1 e
        have hagree : ∀ v, inSZ Z012 v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true := by
          intro v hv
          have hv7 : vtxBit v = 7 := by
            have : ∀ b : Fin 16, inSZ Z012 (vtx b) → b = 7 := by decide
            exact this (vtxBit v) (by rwa [vtx_vtxBit])
          rw [hv7]
          have : ∀ a b : Fin 5, a.1 < 4 → b.1 < 4 → insertBit 7 a true = insertBit 7 b true := by decide
          exact this i₀ i₁ hi₀ hi₁
        have h := eval_ord2n1_diff_eq_zero hP hc h0 hg hn2 hIH hagree hidx hb0 hb1 e
        simp only [eval_order2nSub1Poly, Fin.sum_univ_four, Fin.isValue,
          show lagW3 0 = vtx 14 by decide, show lagW3 1 = vtx 13 by decide,
          show lagW3 2 = vtx 11 by decide, show lagW3 3 = vtx 7 by decide] at h
        have hsucc3 : ∀ a : Fin 5, a.1 < 4 → a.succAbove 3 = 4 := by decide
        have hpd7_i : ∀ (a : Fin 5), a.1 < 4 → ∀ (e' : Fin 26 → K),
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) a true)) (pderiv (vtx 7) Phi) =
              c0 * ((n : K) * (-(r 3 * e' 7)) ^ (n - 1)) := by
          intro a ha e'
          have hac : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a ha; decide
          rcases hac with rfl | rfl | rfl | rfl
          · exact hpd7_eq _ (e' 7) (e' 7) (e' 11) (e' 13)
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 7 0 4 (by decide), hL1_4])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 3 0 7 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 5 0 11 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 6 0 13 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 11 0 3 (by decide), hL1_3])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 13 0 2 (by decide), hL1_2])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 14 0 1 (by decide), hL1_1])
          · exact hpd7_eq _ (e' 7) (e' 7) (e' 11) (e' 14)
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 7 1 4 (by decide), hL1_4])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 3 1 7 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 5 1 11 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 6 1 14 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 11 1 3 (by decide), hL1_3])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 13 1 2 (by decide), hL1_2])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 14 1 0 (by decide), hL1_0])
          · exact hpd7_eq _ (e' 7) (e' 7) (e' 13) (e' 14)
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 7 2 4 (by decide), hL1_4])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 3 2 7 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 5 2 13 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 6 2 14 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 11 2 3 (by decide), hL1_3])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 13 2 1 (by decide), hL1_1])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 14 2 0 (by decide), hL1_0])
          · exact hpd7_eq _ (e' 7) (e' 11) (e' 13) (e' 14)
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 7 3 4 (by decide), hL1_4])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 3 3 11 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 5 3 13 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_some r e' 6 3 14 (by decide)])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 11 3 2 (by decide), hL1_2])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 13 3 1 (by decide), hL1_1])
              (by simp only [vtxBit_vtx]; rw [z1Val_at_w4 r e' 14 3 0 (by decide), hL1_0])
        rw [hsucc3 i₀ hi₀, hsucc3 i₁ hi₁, hpd7_i i₀ hi₀ e, hpd7_i i₁ hi₁ e,
            hpd7_i i₀ hi₀ (Function.update e idx 0), hpd7_i i₁ hi₁ (Function.update e idx 0)] at h
        linear_combination h
      -- Helper: closed-form `pderiv (vtx 11/13/14) Phi` on `U_0, U_1, U_2, U_3` and `lowAssign` on `j = 0, 1, 2, 3`!
      have hpd11 : ∀ g : Vertex 4 → K, eval g (pderiv (vtx 11) Phi) =
          d3 * g (vtx 7) ^ (n - 1) + d35 * g (vtx 13) * g (vtx 7) ^ (n - 2) +
          d36 * g (vtx 14) * g (vtx 7) ^ (n - 2) +
          (if 3 ≤ n then d356 * g (vtx 13) * g (vtx 14) * g (vtx 7) ^ (n - 3) else 0) := fun g ↦ by
        rw [hPhi, pderiv_b1_phiZ3 hdist]; by_cases h3 : 3 ≤ n <;> simp [h3]
      have hpd13 : ∀ g : Vertex 4 → K, eval g (pderiv (vtx 13) Phi) =
          d5 * g (vtx 7) ^ (n - 1) + d35 * g (vtx 11) * g (vtx 7) ^ (n - 2) +
          d56 * g (vtx 14) * g (vtx 7) ^ (n - 2) +
          (if 3 ≤ n then d356 * g (vtx 11) * g (vtx 14) * g (vtx 7) ^ (n - 3) else 0) := fun g ↦ by
        rw [hPhi, pderiv_b2_phiZ3 hdist]; by_cases h3 : 3 ≤ n <;> simp [h3]
      have hpd14 : ∀ g : Vertex 4 → K, eval g (pderiv (vtx 14) Phi) =
          d6 * g (vtx 7) ^ (n - 1) + d36 * g (vtx 11) * g (vtx 7) ^ (n - 2) +
          d56 * g (vtx 13) * g (vtx 7) ^ (n - 2) +
          (if 3 ≤ n then d356 * g (vtx 11) * g (vtx 13) * g (vtx 7) ^ (n - 3) else 0) := fun g ↦ by
        rw [hPhi, pderiv_b3_phiZ3 hdist]; by_cases h3 : 3 ≤ n <;> simp [h3]
      have hlow_eval : ∀ (j : Fin 5) (e : Fin 26 → K), eval (lowAssign e j) Phi =
          eval (lowAssign e j) (phiZ3 (vtx 7) (vtx 3) (vtx 5) (vtx 6) (vtx 11) (vtx 13) (vtx 14) n
            c0 c3 c5 c6 c35 c36 c56 c356 d3 d5 d6 d35 d36 d56 d356) := fun j e ↦ by rw [hPhi]
      -- Simplify `z1Val` and `lowAssign` on the 7 variables for `i ∈ {0, 1, 2, 3}` and `j ∈ {0, 1, 2, 3}`!
      have hlow0 : ∀ (e : Fin 26 → K), lowAssign e 0 (vtx 7) = e 14 ∧ lowAssign e 0 (vtx 3) = e 6 ∧ lowAssign e 0 (vtx 5) = e 10 ∧
          lowAssign e 0 (vtx 6) = e 12 ∧ lowAssign e 0 (vtx 11) = e 21 ∧ lowAssign e 0 (vtx 13) = e 24 ∧ lowAssign e 0 (vtx 14) = e 25 := fun e ↦
        ⟨lowAssign_at_some e 0 7 14 (by decide), lowAssign_at_some e 0 3 6 (by decide), lowAssign_at_some e 0 5 10 (by decide),
         lowAssign_at_some e 0 6 12 (by decide), lowAssign_at_some e 0 11 21 (by decide), lowAssign_at_some e 0 13 24 (by decide),
         lowAssign_at_some e 0 14 25 (by decide)⟩
      have hlow1 : ∀ (e : Fin 26 → K), lowAssign e 1 (vtx 7) = e 13 ∧ lowAssign e 1 (vtx 3) = e 5 ∧ lowAssign e 1 (vtx 5) = e 9 ∧
          lowAssign e 1 (vtx 6) = e 12 ∧ lowAssign e 1 (vtx 11) = e 20 ∧ lowAssign e 1 (vtx 13) = e 23 ∧ lowAssign e 1 (vtx 14) = e 25 := fun e ↦
        ⟨lowAssign_at_some e 1 7 13 (by decide), lowAssign_at_some e 1 3 5 (by decide), lowAssign_at_some e 1 5 9 (by decide),
         lowAssign_at_some e 1 6 12 (by decide), lowAssign_at_some e 1 11 20 (by decide), lowAssign_at_some e 1 13 23 (by decide),
         lowAssign_at_some e 1 14 25 (by decide)⟩
      have hlow2 : ∀ (e : Fin 26 → K), lowAssign e 2 (vtx 7) = e 11 ∧ lowAssign e 2 (vtx 3) = e 3 ∧ lowAssign e 2 (vtx 5) = e 9 ∧
          lowAssign e 2 (vtx 6) = e 10 ∧ lowAssign e 2 (vtx 11) = e 18 ∧ lowAssign e 2 (vtx 13) = e 23 ∧ lowAssign e 2 (vtx 14) = e 24 := fun e ↦
        ⟨lowAssign_at_some e 2 7 11 (by decide), lowAssign_at_some e 2 3 3 (by decide), lowAssign_at_some e 2 5 9 (by decide),
         lowAssign_at_some e 2 6 10 (by decide), lowAssign_at_some e 2 11 18 (by decide), lowAssign_at_some e 2 13 23 (by decide),
         lowAssign_at_some e 2 14 24 (by decide)⟩
      have hlow3 : ∀ (e : Fin 26 → K), lowAssign e 3 (vtx 7) = e 7 ∧ lowAssign e 3 (vtx 3) = e 3 ∧ lowAssign e 3 (vtx 5) = e 5 ∧
          lowAssign e 3 (vtx 6) = e 6 ∧ lowAssign e 3 (vtx 11) = e 18 ∧ lowAssign e 3 (vtx 13) = e 20 ∧ lowAssign e 3 (vtx 14) = e 21 := fun e ↦
        ⟨lowAssign_at_some e 3 7 7 (by decide), lowAssign_at_some e 3 3 3 (by decide), lowAssign_at_some e 3 5 5 (by decide),
         lowAssign_at_some e 3 6 6 (by decide), lowAssign_at_some e 3 11 18 (by decide), lowAssign_at_some e 3 13 20 (by decide),
         lowAssign_at_some e 3 14 21 (by decide)⟩
      have hz0 : ∀ e, z1Val r e 0 (insertBit 7 0 true) = -(r 3 * e 7) ∧ z1Val r e 0 (insertBit 11 0 true) = -(r 3 * e 7) ∧
          z1Val r e 0 (insertBit 13 0 true) = -(r 3 * e 11) ∧ z1Val r e 0 (insertBit 14 0 true) = -(r 3 * e 13) := fun e ↦
        ⟨by rw [z1Val_at_w4 r e 7 0 4 (by decide), hL1_4], by rw [z1Val_at_w4 r e 11 0 3 (by decide), hL1_3],
         by rw [z1Val_at_w4 r e 13 0 2 (by decide), hL1_2], by rw [z1Val_at_w4 r e 14 0 1 (by decide), hL1_1]⟩
      have hz1 : ∀ e, z1Val r e 0 (insertBit 7 1 true) = -(r 3 * e 7) ∧ z1Val r e 0 (insertBit 11 1 true) = -(r 3 * e 7) ∧
          z1Val r e 0 (insertBit 13 1 true) = -(r 3 * e 11) ∧ z1Val r e 0 (insertBit 14 1 true) = -(r 3 * e 14) := fun e ↦
        ⟨by rw [z1Val_at_w4 r e 7 1 4 (by decide), hL1_4], by rw [z1Val_at_w4 r e 11 1 3 (by decide), hL1_3],
         by rw [z1Val_at_w4 r e 13 1 2 (by decide), hL1_2], by rw [z1Val_at_w4 r e 14 1 0 (by decide), hL1_0]⟩
      have hz2 : ∀ e, z1Val r e 0 (insertBit 7 2 true) = -(r 3 * e 7) ∧ z1Val r e 0 (insertBit 11 2 true) = -(r 3 * e 7) ∧
          z1Val r e 0 (insertBit 13 2 true) = -(r 3 * e 13) ∧ z1Val r e 0 (insertBit 14 2 true) = -(r 3 * e 14) := fun e ↦
        ⟨by rw [z1Val_at_w4 r e 7 2 4 (by decide), hL1_4], by rw [z1Val_at_w4 r e 11 2 3 (by decide), hL1_3],
         by rw [z1Val_at_w4 r e 13 2 1 (by decide), hL1_1], by rw [z1Val_at_w4 r e 14 2 0 (by decide), hL1_0]⟩
      have hz3 : ∀ e, z1Val r e 0 (insertBit 7 3 true) = -(r 3 * e 7) ∧ z1Val r e 0 (insertBit 11 3 true) = -(r 3 * e 11) ∧
          z1Val r e 0 (insertBit 13 3 true) = -(r 3 * e 13) ∧ z1Val r e 0 (insertBit 14 3 true) = -(r 3 * e 14) := fun e ↦
        ⟨by rw [z1Val_at_w4 r e 7 3 4 (by decide), hL1_4], by rw [z1Val_at_w4 r e 11 3 2 (by decide), hL1_2],
         by rw [z1Val_at_w4 r e 13 3 1 (by decide), hL1_1], by rw [z1Val_at_w4 r e 14 3 0 (by decide), hL1_0]⟩
      -- **Witness 1 (kills `c3 = 0`):** pair `(2, 3)`, kill `idx = 3`, `e = {3: 1, 7: 1}`!
      have hc3 : c3 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 3 ∨ k = 7 then 1 else 0
        have h := hord_diff 2 3 (by decide) (by decide) 3 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
            show (2 : Fin 5).succAbove 2 = 3 by decide,
            show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
            show (3 : Fin 5).succAbove 2 = 2 by decide] at h
        simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
          hz2, hz3, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self, hd3_s, hsign] at h
        have h' : c3 * c3 * (r 3)⁻¹ = 0 := by linear_combination h
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (inv_ne_zero hr3))
      have hd3_0 : d3 = 0 := by rw [hd3_s, hc3, mul_zero]
      -- **Witness 2 (kills `c5 = 0 ∧ c35 = 0`):** `5a` + `5b(1)` + `5b(2)`!
      have h5_A : c5 * (c5 * r 3 - c35) = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 7 ∨ k = 9 ∨ k = 11 then 1 else 0
        have h := hord_diff 1 2 (by decide) (by decide) 9 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
            show (1 : Fin 5).succAbove 2 = 3 by decide,
            show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
            show (2 : Fin 5).succAbove 2 = 3 by decide] at h
        simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
          hz1, hz2, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self,
          hc3, hd3_0, hd5_s, hd35_s, hsign, hpow2] at h
        field_simp [hr3] at h
        have : c5 * (c5 * r 3 - c35) = 0 := by linear_combination h
        exact this
      have h5_B : ∀ (t : K),
          let e : Fin 26 → K := fun k ↦ if k = 7 then t else if k = 3 ∨ k = 5 ∨ k = 11 then 1 else 0
          (d35 * (-r 3) * (-(r 3 * t)) ^ (n - 2)) * (c5 * t ^ (n - 1) + c35 * t ^ (n - 2)) = 0 := by
        intro t e
        have h := hord_diff 1 3 (by decide) (by decide) 5 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
            show (1 : Fin 5).succAbove 2 = 3 by decide,
            show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
            show (3 : Fin 5).succAbove 2 = 2 by decide] at h
        simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
          hz1, hz3, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self,
          hc3, hd3_0] at h
        linear_combination h
      have hc5_35 : c5 = 0 ∧ c35 = 0 := by
        refine kill_pair_Z012 hr3 h5_A ?_ ?_
        · have h := h5_B 1
          simp only [one_pow, mul_one, hd35_s, hpow2] at h
          field_simp [hr3] at h
          have : c35 * (c35 + c5) = 0 := by linear_combination -h
          exact this
        · intro hr31 hc35eq
          have h := h5_B 2
          simp only [hr31, hc35eq, hd35_s] at h
          norm_num at h
          rw [show (2 : K) ^ (n - 1) = 2 ^ (n - 2) * 2 by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]] at h
          rcases h with h0 | h1
          · exact h0
          · have h' : c5 * 2 ^ (n - 2) = 0 := by linear_combination h1
            exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ two_ne_zero)
      obtain ⟨hc5, hc35⟩ := hc5_35
      have hd5_0 : d5 = 0 := by rw [hd5_s, hc5, mul_zero]
      have hd35_0 : d35 = 0 := by rw [hd35_s, hc35, mul_zero]
      -- **Witness 3 (kills `c6 = 0 ∧ c36 = 0`):** `6a` + `6b(1)` + `6b(2)`!
      have h6_A : c6 * (c6 * r 3 - c36) = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 7 ∨ k = 12 ∨ k = 13 then 1 else 0
        have h := hord_diff 0 1 (by decide) (by decide) 12 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
            show (0 : Fin 5).succAbove 2 = 3 by decide,
            show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
            show (1 : Fin 5).succAbove 2 = 3 by decide] at h
        simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
          hz0, hz1, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self,
          hc3, hd3_0, hc5, hd5_0, hc35, hd35_0, hd6_s, hd36_s, hsign, hpow2] at h
        field_simp [hr3] at h
        have : c6 * (c6 * r 3 - c36) = 0 := by linear_combination h
        exact this
      have h6_B : ∀ (t : K),
          (d36 * (-r 3) * (-(r 3 * t)) ^ (n - 2)) * (c6 * t ^ (n - 1) + c36 * t ^ (n - 2)) = 0 := by
        intro t
        let e : Fin 26 → K := fun k ↦ if k = 7 then t else if k = 3 ∨ k = 6 ∨ k = 13 then 1 else 0
        have h := hord_diff 0 3 (by decide) (by decide) 6 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
            show (0 : Fin 5).succAbove 2 = 3 by decide,
            show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
            show (3 : Fin 5).succAbove 2 = 2 by decide] at h
        simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
          hz0, hz3, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self,
          hc3, hd3_0, hc5, hd5_0, hc35, hd35_0] at h
        linear_combination h
      have hc6_36 : c6 = 0 ∧ c36 = 0 := by
        refine kill_pair_Z012 hr3 h6_A ?_ ?_
        · have h := h6_B 1
          simp only [one_pow, mul_one, hd36_s, hpow2] at h
          field_simp [hr3] at h
          have : c36 * (c36 + c6) = 0 := by linear_combination -h
          exact this
        · intro hr31 hc36eq
          have h := h6_B 2
          simp only [hr31, hc36eq, hd36_s] at h
          norm_num at h
          rw [show (2 : K) ^ (n - 1) = 2 ^ (n - 2) * 2 by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]] at h
          rcases h with h0 | h1
          · exact h0
          · have h' : c6 * 2 ^ (n - 2) = 0 := by linear_combination h1
            exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ two_ne_zero)
      obtain ⟨hc6, hc36⟩ := hc6_36
      have hd6_0 : d6 = 0 := by rw [hd6_s, hc6, mul_zero]
      have hd36_0 : d36 = 0 := by rw [hd36_s, hc36, mul_zero]
      -- **Witness 4 (kills `c56 = 0` and `3 ≤ n → c356 = 0`):** split `3 ≤ n` vs `n = 2`!
      have hc56_356 : c56 = 0 ∧ (3 ≤ n → c356 = 0) := by
        by_cases hn3 : 3 ≤ n
        · have hpow3 := pow_sub_three_of_neg_pow_eq_one hr3 hn3 hsign
          have hd356_eq3 := hd356_s hn3
          have h56_A : c56 * (c56 * r 3 - c356) = 0 := by
            let e : Fin 26 → K := fun k ↦ if k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 12 ∨ k = 13 then 1 else 0
            have h := hord_diff 0 1 (by decide) (by decide) 12 (by decide) (by decide) (by decide) e
            dsimp only at h
            rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
                show (0 : Fin 5).succAbove 2 = 3 by decide,
                show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
                show (1 : Fin 5).succAbove 2 = 3 by decide] at h
            simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
              hz0, hz1, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
            norm_num at h
            simp only [hn3, ↓reduceIte, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
              zero_pow (by omega : n - 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
              hc3, hd3_0, hc5, hd5_0, hc6, hd6_0, hc35, hd35_0, hc36, hd36_0,
              hd56_s, hd356_eq3, hpow2, hpow3] at h
            field_simp [hr3] at h
            have : c56 * (c56 * r 3 - c356) = 0 := by linear_combination -h
            exact this
          have h56_B : ∀ (t : K),
              (d356 * (-r 3) * (-r 3) * (-(r 3 * t)) ^ (n - 3)) * (c56 * t ^ (n - 2) + c356 * t ^ (n - 3)) = 0 := by
            intro t
            let e : Fin 26 → K := fun k ↦ if k = 7 then t else if k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 11 ∨ k = 13 then 1 else 0
            have h := hord_diff 0 3 (by decide) (by decide) 6 (by decide) (by decide) (by decide) e
            dsimp only at h
            rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
                show (0 : Fin 5).succAbove 2 = 3 by decide,
                show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
                show (3 : Fin 5).succAbove 2 = 2 by decide] at h
            simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
              hz0, hz3, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
            norm_num at h
            simp only [hn3, ↓reduceIte, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
              zero_pow (by omega : n - 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
              hc3, hd3_0, hc5, hd5_0, hc6, hd6_0, hc35, hd35_0, hc36, hd36_0] at h
            linear_combination h
          have hpair : c56 = 0 ∧ c356 = 0 := by
            refine kill_pair_Z012 hr3 h56_A ?_ ?_
            · have h := h56_B 1
              simp only [one_pow, mul_one, hd356_eq3, hpow3] at h
              field_simp [hr3] at h
              have : c356 * (c356 + c56) = 0 := by linear_combination h
              exact this
            · intro hr31 hc356eq
              have h := h56_B 2
              simp only [hr31, hc356eq, hd356_eq3] at h
              norm_num at h
              rw [show (2 : K) ^ (n - 2) = 2 ^ (n - 3) * 2 by rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]] at h
              rcases h with h0 | h1
              · exact h0
              · have h' : c56 * 2 ^ (n - 3) = 0 := by linear_combination h1
                exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ two_ne_zero)
          exact ⟨hpair.1, fun _ ↦ hpair.2⟩
        · have hn_eq2 : n = 2 := by omega
          refine ⟨?_, fun h3 ↦ absurd h3 hn3⟩
          let e : Fin 26 → K := fun k ↦ if k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 12 ∨ k = 13 then 1 else 0
          have h := hord_diff 0 1 (by decide) (by decide) 12 (by decide) (by decide) (by decide) e
          dsimp only at h
          rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
              show (0 : Fin 5).succAbove 2 = 3 by decide,
              show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
              show (1 : Fin 5).succAbove 2 = 3 by decide] at h
          simp only [hpd11, hpd13, hpd14, hlow_eval, eval_phiZ3, vtxBit_vtx,
            hz0, hz1, hlow0, hlow1, hlow2, hlow3, Function.update_apply, e] at h
          simp only [hn3, ↓reduceIte] at h
          norm_num at h
          simp only [hn_eq2, Nat.reduceSub, pow_zero, pow_one,
            mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
            hc3, hd3_0, hc5, hd5_0, hc6, hd6_0, hc35, hd35_0, hc36, hd36_0, hd56_s] at h
          field_simp [hr3] at h
          have : c56 * c56 = 0 := by linear_combination h
          exact mul_self_eq_zero.mp this
      exact ⟨hc3, hc5, hc6, hc35, hc36, hc56_356.1, hc56_356.2⟩
    · -- Case 1: `(-r 3) ^ (n - 1) ≠ 1` → Order-`n` `U_2 = U_3`, `U_1 = U_2`, `U_0 = U_1` kill all 7 `c_A`!
      have hfne : 1 - (-r 3) ^ (n - 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hsign)
      have hne_pow : ∀ k : ℕ, (-r 3) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (neg_ne_zero.mpr hr3)
      have h23 : ∀ e : Fin 26 → K,
          (1 - (-r 3) ^ (n - 1)) * (e 7 - e 11) * (
            c3 * (-(r 3 * e 7)) ^ (n - 1) + c35 * e 13 * (-(r 3 * e 7)) ^ (n - 2) +
            c36 * e 14 * (-(r 3 * e 7)) ^ (n - 2) +
            (if 3 ≤ n then c356 * e 13 * e 14 * (-(r 3 * e 7)) ^ (n - 3) else 0)) = 0 := fun e ↦ by
        have h := hadj 2 (by decide) e
        rw [show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide, hU2, hU3] at h
        by_cases h3 : 3 ≤ n <;> simp only [h3, ↓reduceIte] at h ⊢ <;> linear_combination h
      have hc3 : c3 = 0 := by
        have h := h23 (fun k ↦ if k = 7 then 1 else 0)
        simp only [↓reduceIte, show (11 : Fin 26) ≠ 7 by decide, show (13 : Fin 26) ≠ 7 by decide,
          show (14 : Fin 26) ≠ 7 by decide, sub_zero, mul_one, mul_zero, zero_mul, add_zero, ite_self] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfne)).resolve_right (hne_pow _)
      have hc35 : c35 = 0 := by
        have h := h23 (fun k ↦ if k = 7 ∨ k = 13 then 1 else 0)
        simp only [true_or, or_true, ↓reduceIte, show ¬((11 : Fin 26) = 7 ∨ (11 : Fin 26) = 13) by decide,
          show ¬((14 : Fin 26) = 7 ∨ (14 : Fin 26) = 13) by decide,
          hc3, sub_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add, ite_self] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfne)).resolve_right (hne_pow _)
      have hc36 : c36 = 0 := by
        have h := h23 (fun k ↦ if k = 7 ∨ k = 14 then 1 else 0)
        simp only [true_or, or_true, ↓reduceIte, show ¬((11 : Fin 26) = 7 ∨ (11 : Fin 26) = 14) by decide,
          show ¬((13 : Fin 26) = 7 ∨ (13 : Fin 26) = 14) by decide,
          hc3, hc35, sub_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add, ite_self] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfne)).resolve_right (hne_pow _)
      have hc356 : 3 ≤ n → c356 = 0 := fun h3 ↦ by
        have h := h23 (fun k ↦ if k = 7 ∨ k = 13 ∨ k = 14 then 1 else 0)
        simp only [h3, true_or, or_true, ↓reduceIte,
          show ¬((11 : Fin 26) = 7 ∨ (11 : Fin 26) = 13 ∨ (11 : Fin 26) = 14) by decide,
          hc3, hc35, hc36, sub_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfne)).resolve_right (hne_pow _)
      have h12 : ∀ e : Fin 26 → K,
          (1 - (-r 3) ^ (n - 1)) * (e 11 - e 13) * (
            c5 * (-(r 3 * e 7)) ^ (n - 1) + c56 * e 14 * (-(r 3 * e 7)) ^ (n - 2)) = 0 := fun e ↦ by
        have h := hadj 1 (by decide) e
        rw [show (1 : Fin 4).castSucc = 1 by decide, show (1 : Fin 4).succ = 2 by decide, hU1, hU2] at h
        by_cases h3 : 3 ≤ n
        · simp only [h3, ↓reduceIte, hc3, hc35, hc36, hc356 h3, zero_mul, add_zero, zero_add] at h
          linear_combination h
        · simp only [h3, ↓reduceIte, hc3, hc35, hc36, zero_mul, add_zero, zero_add] at h
          linear_combination h
      have hc5 : c5 = 0 := by
        have h := h12 (fun k ↦ if k = 7 ∨ k = 11 then 1 else 0)
        simp only [true_or, or_true, ↓reduceIte, show ¬((13 : Fin 26) = 7 ∨ (13 : Fin 26) = 11) by decide,
          show ¬((14 : Fin 26) = 7 ∨ (14 : Fin 26) = 11) by decide,
          sub_zero, mul_one, mul_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfne)).resolve_right (hne_pow _)
      have hc56 : c56 = 0 := by
        have h := h12 (fun k ↦ if k = 7 ∨ k = 11 ∨ k = 14 then 1 else 0)
        simp only [true_or, or_true, ↓reduceIte,
          show ¬((13 : Fin 26) = 7 ∨ (13 : Fin 26) = 11 ∨ (13 : Fin 26) = 14) by decide,
          hc5, sub_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfne)).resolve_right (hne_pow _)
      have hc6 : c6 = 0 := by
        have h := hadj 0 (by decide) (fun k ↦ if k = 7 ∨ k = 13 then 1 else 0)
        rw [show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide, hU0, hU1] at h
        simp only [true_or, or_true, ↓reduceIte, show ¬((11 : Fin 26) = 7 ∨ (11 : Fin 26) = 13) by decide,
          show ¬((14 : Fin 26) = 7 ∨ (14 : Fin 26) = 13) by decide,
          hc3, hc5, hc35, hc36, hc56, zero_mul, mul_zero, mul_one, add_zero, zero_add, ite_self] at h
        have h' : (1 - (-r 3) ^ (n - 1)) * (c6 * (-r 3) ^ (n - 1)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hfne)).resolve_right (hne_pow _)
      exact ⟨hc3, hc5, hc6, hc35, hc36, hc56, hc356⟩
  -- Finish: `Phi = C c0 * X (vtx 7) ^ n`, which has `degreeOf v = 0` for all `v ∉ S_Z`!
  obtain ⟨hc3, hc5, hc6, hc35, hc36, hc56, hc356⟩ := hall_c0
  have hPhi_pure : Phi = C c0 * X (vtx 7) ^ n := by
    rw [hPhi]; unfold phiZ3
    rw [hd3_eq, hd5_eq, hd6_eq, hd35_eq, hd36_eq, hd56_eq, hc3, hc5, hc6, hc35, hc36, hc56]
    by_cases h3 : 3 ≤ n
    · rw [ite_eq_left h3, ite_eq_left h3, hd356_eq h3, hc356 h3]; simp
    · rw [ite_eq_right h3, ite_eq_right h3]; simp
  intro v hv
  rw [hPhi_pure]
  have hne : v ≠ vtx 7 := fun h ↦ hv (h.symm ▸ (by decide : inSZ Z012 (vtx 7)))
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact (degreeOf_pow_le v _ _).trans (by rw [degreeOf_X, ite_eq_right hne, mul_zero])

end OrbitZ012

/-! ## Orbit 8: `Z = {0, 2, 3}` (`r 0 = r 2 = r 3 = 0`, `r 1 ≠ 0`, `S_Z = {vtx 13}`) -/

section OrbitZ023

variable {K : Type*} [Field K]

abbrev Z023 : Finset (Fin 4) := {0, 2, 3}

set_option maxHeartbeats 1200000 in
theorem orbit_Z023_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 = 0) (hr1 : r 1 ≠ 0) (hr2 : r 2 = 0) (hr3 : r 3 = 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z023 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z023 v → (phiPart P n).degreeOf v = 0 := by
  have hZ : ∀ k ∈ Z023, r k = 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hr0
    · rcases Finset.mem_insert.mp hk' with rfl | hk''
      · exact hr2
      · rw [Finset.mem_singleton.mp hk'']; exact hr3
  have hseg_zero : ∀ b : Fin 16, b ≠ 15 → b ≠ 13 → segreGrad r b = 0 := fun b hb15 hb13 ↦ by
    fin_cases b <;>
      simp_all [segreGrad_0, segreGrad_1, segreGrad_2, segreGrad_3, segreGrad_4, segreGrad_5,
        segreGrad_6, segreGrad_7, segreGrad_8, segreGrad_9, segreGrad_10, segreGrad_11,
        segreGrad_12, segreGrad_13, segreGrad_14]
  have hseg13 : segreGrad r 13 = r 1 := segreGrad_13 r
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z023 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: `C4 (p = 1)` restricts `pderiv v Phi` (`v ∈ {0, 1, 4, 8, 5, 9, 12}`) to `u 1 = false` (`{0,1,4,5,8,9,12,13}`)!
  have hC4_0 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 0) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 0) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at h
  have hC4_1 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 1) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 1) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((1 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at h
  have hC4_4 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 4) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 8) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((1 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide] at h
  have hC4_8 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 8) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 15) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((1 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide] at h
  have hC4_5 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 5) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 9) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((1 : Fin 4).castSucc.succAbove q)) = vtx 5 by decide] at h
  have hC4_9 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 9) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 16) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((1 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide] at h
  have hC4_12 : ∀ u : Vertex 4, u 1 = true → (pderiv (vtx 12) Phi).degreeOf u = 0 := by
    have h := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 22) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((1 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide] at h
  -- Step 2: Kill `pderiv (vtx 0/4/8) Phi = 0` via `U_1` injectivity and `pderiv (vtx 1) Phi = 0` via `U_2` injectivity!
  let S_low : Finset (Vertex 4) := {vtx 0, vtx 1, vtx 4, vtx 5, vtx 8, vtx 9, vtx 12, vtx 13}
  let fU1 : Vertex 4 → Fin 26 := fun u ↦
    match (vtxBit u).1 with
    | 0 => 2 | 1 => 3 | 4 => 10 | 5 => 11 | 8 => 17 | 9 => 18 | 12 => 24 | 13 => 23 | _ => 0
  let fU2 : Vertex 4 → Fin 26 := fun u ↦
    match (vtxBit u).1 with
    | 0 => 4 | 1 => 5 | 4 => 12 | 5 => 13 | 8 => 19 | 9 => 20 | 12 => 25 | 13 => 23 | _ => 0
  let sc13 : Vertex 4 → K := fun u ↦ if u = vtx 13 then -r 1 else 1
  have hkill_U1 : ∀ (Q : MvPolynomial (Vertex 4) K),
      (∀ u : Vertex 4, u 1 = true → Q.degreeOf u = 0) →
      eval₂ C (up1Poly r 1) Q = 0 → Q = 0 := fun Q hQ hze ↦ by
    refine eq_zero_of_eval₂_up1Poly_eq_zero_scaled (S := S_low) (f := fU1) (sc := sc13) ?_ ?_ ?_ ?_ hze
    · intro u hu
      have hu1 : u 1 = true := by
        have h : ∀ b : Fin 16, vtx b ∉ S_low → vtx b 1 = true := by decide
        have := h (vtxBit u) (by rwa [vtx_vtxBit]); rwa [vtx_vtxBit] at this
      exact hQ u hu1
    · intro u1 hu1 u2 hu2 heq
      have hall : ∀ b1 b2 : Fin 16, vtx b1 ∈ S_low → vtx b2 ∈ S_low → fU1 (vtx b1) = fU1 (vtx b2) → b1 = b2 := by decide
      rw [← vtx_vtxBit u1, ← vtx_vtxBit u2]
      exact congrArg vtx (hall (vtxBit u1) (vtxBit u2) (by rwa [vtx_vtxBit]) (by rwa [vtx_vtxBit])
        (by rwa [vtx_vtxBit, vtx_vtxBit]))
    · intro u _; by_cases h13 : u = vtx 13 <;> simp [sc13, h13, hr1]
    · intro u hu
      have hb_cases : vtxBit u = 0 ∨ vtxBit u = 1 ∨ vtxBit u = 4 ∨ vtxBit u = 5 ∨
          vtxBit u = 8 ∨ vtxBit u = 9 ∨ vtxBit u = 12 ∨ vtxBit u = 13 := by
        have : ∀ b : Fin 16, vtx b ∈ S_low → b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 ∨ b = 8 ∨ b = 9 ∨ b = 12 ∨ b = 13 := by decide
        exact this (vtxBit u) (by rwa [vtx_vtxBit])
      rcases hb_cases with hb | hb | hb | hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 0 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 0 2 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 1 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 1 3 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 4 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 4 10 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 5 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 5 11 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 8 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 8 17 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 9 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 9 18 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, show (vtx 12 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 1 12 24 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU1, sc13, vtxBit_vtx, ↓reduceIte, ← hseg13]
        exact up1Poly_w4_singleSZ (by decide) hseg_zero 1 13 23 (by decide) (by decide) (by decide)
  have hkill_U2 : ∀ (Q : MvPolynomial (Vertex 4) K),
      (∀ u : Vertex 4, u 1 = true → Q.degreeOf u = 0) →
      eval₂ C (up1Poly r 2) Q = 0 → Q = 0 := fun Q hQ hze ↦ by
    refine eq_zero_of_eval₂_up1Poly_eq_zero_scaled (S := S_low) (f := fU2) (sc := sc13) ?_ ?_ ?_ ?_ hze
    · intro u hu
      have hu1 : u 1 = true := by
        have h : ∀ b : Fin 16, vtx b ∉ S_low → vtx b 1 = true := by decide
        have := h (vtxBit u) (by rwa [vtx_vtxBit]); rwa [vtx_vtxBit] at this
      exact hQ u hu1
    · intro u1 hu1 u2 hu2 heq
      have hall : ∀ b1 b2 : Fin 16, vtx b1 ∈ S_low → vtx b2 ∈ S_low → fU2 (vtx b1) = fU2 (vtx b2) → b1 = b2 := by decide
      rw [← vtx_vtxBit u1, ← vtx_vtxBit u2]
      exact congrArg vtx (hall (vtxBit u1) (vtxBit u2) (by rwa [vtx_vtxBit]) (by rwa [vtx_vtxBit])
        (by rwa [vtx_vtxBit, vtx_vtxBit]))
    · intro u _; by_cases h13 : u = vtx 13 <;> simp [sc13, h13, hr1]
    · intro u hu
      have hb_cases : vtxBit u = 0 ∨ vtxBit u = 1 ∨ vtxBit u = 4 ∨ vtxBit u = 5 ∨
          vtxBit u = 8 ∨ vtxBit u = 9 ∨ vtxBit u = 12 ∨ vtxBit u = 13 := by
        have : ∀ b : Fin 16, vtx b ∈ S_low → b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 ∨ b = 8 ∨ b = 9 ∨ b = 12 ∨ b = 13 := by decide
        exact this (vtxBit u) (by rwa [vtx_vtxBit])
      rcases hb_cases with hb | hb | hb | hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 0 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 0 4 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 1 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 1 5 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 4 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 4 12 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 5 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 5 13 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 8 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 8 19 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 9 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 9 20 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, show (vtx 12 ≠ vtx 13) by decide, ↓reduceIte]; exact up1Poly_at_some r 2 12 25 (by decide)
      · rw [← vtx_vtxBit u, hb]; simp only [fU2, sc13, vtxBit_vtx, ↓reduceIte, ← hseg13]
        exact up1Poly_w4_singleSZ (by decide) hseg_zero 2 13 23 (by decide) (by decide) (by decide)
  have hd0 : pderiv (vtx 0) Phi = 0 := hkill_U1 _ hC4_0 (by
    have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 0) (by decide) (idx := 2) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((0 : Fin 4).succ.succAbove q)) = vtx 0 by decide] at h)
  have hd4 : pderiv (vtx 4) Phi = 0 := hkill_U1 _ hC4_4 (by
    have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 0) (by decide) (idx := 10) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 10) ((0 : Fin 4).succ.succAbove q)) = vtx 4 by decide] at h)
  have hd8 : pderiv (vtx 8) Phi = 0 := hkill_U1 _ hC4_8 (by
    have h := ruleBloc_right hP hc h0 hg hZ (by omega) hIH (k := 0) (by decide) (idx := 17) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((0 : Fin 4).succ.succAbove q)) = vtx 8 by decide] at h)
  have hd1 : pderiv (vtx 1) Phi = 0 := hkill_U2 _ hC4_1 (by
    have h := ruleBloc_left hP hc h0 hg hZ (by omega) hIH (k := 2) (by decide) (idx := 5) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((2 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at h)
  -- Step 3: `pullback_C1` (`p = 1`) kills `pderiv (vtx 2/3/6/10) Phi = 0`!
  have hd2 : pderiv (vtx 2) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 4) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).succ.succAbove q)) = vtx 0 by decide, hd0] at h
    simpa using h
  have hd3 : pderiv (vtx 3) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 5) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 4).castSucc.succAbove q)) = vtx 3 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 4).succ.succAbove q)) = vtx 1 by decide, hd1] at h
    simpa using h
  have hd6 : pderiv (vtx 6) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 12) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).castSucc.succAbove q)) = vtx 6 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).succ.succAbove q)) = vtx 4 by decide, hd4] at h
    simpa using h
  have hd10 : pderiv (vtx 10) Phi = 0 := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).succ.succAbove q)) = vtx 8 by decide, hd8] at h
    simpa using h
  -- Step 4: Decompose `Phi` via `decomp_Z3_split` (`vSZ=13, a=(12,5,9), b=(14,7,11)`)!
  have hdist : ([vtx 13, vtx 12, vtx 5, vtx 9, vtx 14, vtx 7, vtx 11] : List (Vertex 4)).Nodup := by decide
  obtain ⟨c0, c1, c2, c3, c12, c13, c23, c123, d1, d2, d3, d12, d13, d23, d123, hPhi⟩ :=
    decomp_Z3_split hn2 (isHomogeneous_phiPart P n) hdist
      (fun u hu ↦ by
        have h : ∀ b : Fin 16, vtx b ∉ ({vtx 13, vtx 12, vtx 5, vtx 9, vtx 14, vtx 7, vtx 11} : Finset (Vertex 4)) →
            b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10 ∨ b = 15 := by decide
        rcases h (vtxBit u) (by rwa [vtx_vtxBit]) with hb | hb | hb | hb | hb | hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd0
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd1
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd2
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd3
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd4
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd6
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd8
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd10
        · rw [← vtx_vtxBit u, hb, vtx_top]; exact hPhi_top)
      (fun u hu ↦ hPhi_ma u (by
        have h : ∀ b : Fin 16, vtx b ∈ ({vtx 12, vtx 5, vtx 9, vtx 14, vtx 7, vtx 11} : Finset (Vertex 4)) → ¬inSZ Z023 (vtx b) := by decide
        exact h (vtxBit u) (by rwa [vtx_vtxBit]) |> fun hh ↦ by rwa [vtx_vtxBit] at hh))
      (fun u hu w hw ↦ by
        have hw1 : w 1 = true := by
          have h : ∀ b : Fin 16, vtx b ∈ ({vtx 14, vtx 7, vtx 11} : Finset (Vertex 4)) → vtx b 1 = true := by decide
          have := h (vtxBit w) (by rwa [vtx_vtxBit]); rwa [vtx_vtxBit] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hC4_12 w hw1
        · exact hC4_5 w hw1
        · exact hC4_9 w hw1)
  change Phi = _ at hPhi
  -- Step 5: `pullback_C1` (`idx=25`: `12→14`) & `pullback_C2` (`idx=11`: `5→7`, `idx=18`: `9→11`)!
  have hpb1_13 : pbMapC1 r 1 (vtx 13) = -C (r 1) * X (vtx 13) := by
    unfold pbMapC1
    rw [show (1 : Fin 4).succ = 2 by decide,
        up1Poly_w4_singleSZ (by decide) hseg_zero 2 13 23 (by decide) (by decide) (by decide),
        hseg13, eval₂_mul, eval₂_C, eval₂_X, ite_eq_left (by decide : vtx5 (initBit 23) (1 : Fin 4).castSucc = false),
        show (fun q : Fin 4 ↦ vtx5 (initBit 23) ((1 : Fin 4).castSucc.succAbove q)) = vtx 13 by decide, map_neg]
  have hpb2_13 : pbMapC2 r 1 (vtx 13) = -C (r 1) * X (vtx 13) := by
    unfold pbMapC2
    rw [show (1 : Fin 4).castSucc = 1 by decide,
        up1Poly_w4_singleSZ (by decide) hseg_zero 1 13 23 (by decide) (by decide) (by decide),
        hseg13, eval₂_mul, eval₂_C, eval₂_X, ite_eq_left (by decide : vtx5 (initBit 23) (1 : Fin 4).succ = false),
        show (fun q : Fin 4 ↦ vtx5 (initBit 23) ((1 : Fin 4).succ.succAbove q)) = vtx 13 by decide, map_neg]
  have hpb1_5 : pbMapC1 r 1 (vtx 5) = X (vtx 7) := pbMapC1_at_some r 1 5 7 13 (by decide) (by decide) (by decide)
  have hpb1_9 : pbMapC1 r 1 (vtx 9) = X (vtx 11) := pbMapC1_at_some r 1 9 11 20 (by decide) (by decide) (by decide)
  have hpb2_12 : pbMapC2 r 1 (vtx 12) = X (vtx 14) := pbMapC2_at_some r 1 12 14 24 (by decide) (by decide) (by decide)
  have hpb2_5 : pbMapC2 r 1 (vtx 5) = X (vtx 7) := pbMapC2_at_some r 1 5 7 11 (by decide) (by decide) (by decide)
  have hpb2_9 : pbMapC2 r 1 (vtx 9) = X (vtx 11) := pbMapC2_at_some r 1 9 11 18 (by decide) (by decide) (by decide)
  have hpb14 : pderiv (vtx 14) Phi = C (r 1)⁻¹ * eval₂ C (pbMapC1 r 1) (pderiv (vtx 12) Phi) := by
    have h := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 25) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 25) ((1 : Fin 4).castSucc.succAbove q)) = vtx 14 by decide,
         show (fun q : Fin 4 ↦ vtx5 (initBit 25) ((1 : Fin 4).succ.succAbove q)) = vtx 12 by decide] at h
  have hpb7 : pderiv (vtx 7) Phi = C (r 1)⁻¹ * eval₂ C (pbMapC2 r 1) (pderiv (vtx 5) Phi) := by
    have h := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 11) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 11) ((1 : Fin 4).succ.succAbove q)) = vtx 7 by decide,
         show (fun q : Fin 4 ↦ vtx5 (initBit 11) ((1 : Fin 4).castSucc.succAbove q)) = vtx 5 by decide] at h
  have hpb11 : pderiv (vtx 11) Phi = C (r 1)⁻¹ * eval₂ C (pbMapC2 r 1) (pderiv (vtx 9) Phi) := by
    have h := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 18) (by decide) (by decide) (by decide)
    rwa [show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((1 : Fin 4).succ.succAbove q)) = vtx 11 by decide,
         show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((1 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide] at h
  obtain ⟨hd1_eq, hd2_eq, hd3_eq, hd12_eq, hd13_eq, hd23_eq, hd123_eq⟩ :=
    phiZ3_pullback_coeffs hdist hPhi (pbMapC1 r 1) (pbMapC2 r 1) (pbMapC2 r 1)
      ⟨hpb1_13, hpb1_5, hpb1_9⟩ ⟨hpb2_13, hpb2_12, hpb2_9⟩ ⟨hpb2_13, hpb2_12, hpb2_5⟩ hpb14 hpb7 hpb11
  -- Exact `L1` closed forms for `Z023`:
  have hL1_0 : ∀ e, L1 r e 0 = -(r 1 * e 24) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 0 24 (by decide), hseg13]
  have hL1_1 : ∀ e, L1 r e 1 = -(r 1 * e 23) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 1 23 (by decide), hseg13]
  have hL1_2 : ∀ e, L1 r e 2 = -(r 1 * e 23) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 2 23 (by decide), hseg13]
  have hL1_3 : ∀ e, L1 r e 3 = -(r 1 * e 20) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 3 20 (by decide), hseg13]
  have hL1_4 : ∀ e, L1 r e 4 = -(r 1 * e 13) := fun e ↦ by rw [L1_singleSZ (by decide) hseg_zero e 4 13 (by decide), hseg13]
  have hadj : ∀ (k : Fin 4), k ∈ Z023 → ∀ (e : Fin 26 → K),
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) Phi =
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) Phi := fun k hk e ↦ by
    have h := congrArg (eval e) (phiPart_adj_eq hP hc h0 hg (by omega) hIH hk)
    rw [eval_eval₂, eval_eval₂] at h
    have hcomp : (eval e).comp (C : K →+* MvPolynomial (Fin 26) K) = RingHom.id K := by ext a; simp
    change eval₂ ((eval e).comp C) _ Phi = eval₂ ((eval e).comp C) _ Phi at h
    rw [hcomp] at h
    simp only [eval_up1Poly] at h
    exact h
  -- Exact `z1Val` tables on `U_0, U_1, U_2, U_3, U_4`:
  have hz0 : ∀ e, z1Val r e 0 (insertBit 13 0 true) = -(r 1 * e 23) ∧ z1Val r e 0 (insertBit 12 0 true) = e 23 ∧
      z1Val r e 0 (insertBit 5 0 true) = e 11 ∧ z1Val r e 0 (insertBit 9 0 true) = e 18 ∧
      z1Val r e 0 (insertBit 14 0 true) = -(r 1 * e 23) ∧ z1Val r e 0 (insertBit 7 0 true) = -(r 1 * e 13) ∧
      z1Val r e 0 (insertBit 11 0 true) = -(r 1 * e 20) := fun e ↦
    ⟨by rw [z1Val_at_w4 r e 13 0 2 (by decide), hL1_2], z1Val_at_some r e 12 0 23 (by decide),
     z1Val_at_some r e 5 0 11 (by decide), z1Val_at_some r e 9 0 18 (by decide),
     by rw [z1Val_at_w4 r e 14 0 1 (by decide), hL1_1], by rw [z1Val_at_w4 r e 7 0 4 (by decide), hL1_4],
     by rw [z1Val_at_w4 r e 11 0 3 (by decide), hL1_3]⟩
  have hz1 : ∀ e, z1Val r e 0 (insertBit 13 1 true) = -(r 1 * e 23) ∧ z1Val r e 0 (insertBit 12 1 true) = e 24 ∧
      z1Val r e 0 (insertBit 5 1 true) = e 11 ∧ z1Val r e 0 (insertBit 9 1 true) = e 18 ∧
      z1Val r e 0 (insertBit 14 1 true) = -(r 1 * e 24) ∧ z1Val r e 0 (insertBit 7 1 true) = -(r 1 * e 13) ∧
      z1Val r e 0 (insertBit 11 1 true) = -(r 1 * e 20) := fun e ↦
    ⟨by rw [z1Val_at_w4 r e 13 1 2 (by decide), hL1_2], z1Val_at_some r e 12 1 24 (by decide),
     z1Val_at_some r e 5 1 11 (by decide), z1Val_at_some r e 9 1 18 (by decide),
     by rw [z1Val_at_w4 r e 14 1 0 (by decide), hL1_0], by rw [z1Val_at_w4 r e 7 1 4 (by decide), hL1_4],
     by rw [z1Val_at_w4 r e 11 1 3 (by decide), hL1_3]⟩
  have hz2 : ∀ e, z1Val r e 0 (insertBit 13 2 true) = -(r 1 * e 23) ∧ z1Val r e 0 (insertBit 12 2 true) = e 25 ∧
      z1Val r e 0 (insertBit 5 2 true) = e 13 ∧ z1Val r e 0 (insertBit 9 2 true) = e 20 ∧
      z1Val r e 0 (insertBit 14 2 true) = -(r 1 * e 24) ∧ z1Val r e 0 (insertBit 7 2 true) = -(r 1 * e 13) ∧
      z1Val r e 0 (insertBit 11 2 true) = -(r 1 * e 20) := fun e ↦
    ⟨by rw [z1Val_at_w4 r e 13 2 1 (by decide), hL1_1], z1Val_at_some r e 12 2 25 (by decide),
     z1Val_at_some r e 5 2 13 (by decide), z1Val_at_some r e 9 2 20 (by decide),
     by rw [z1Val_at_w4 r e 14 2 0 (by decide), hL1_0], by rw [z1Val_at_w4 r e 7 2 4 (by decide), hL1_4],
     by rw [z1Val_at_w4 r e 11 2 3 (by decide), hL1_3]⟩
  have hz3 : ∀ e, z1Val r e 0 (insertBit 13 3 true) = -(r 1 * e 23) ∧ z1Val r e 0 (insertBit 12 3 true) = e 25 ∧
      z1Val r e 0 (insertBit 5 3 true) = e 13 ∧ z1Val r e 0 (insertBit 9 3 true) = e 23 ∧
      z1Val r e 0 (insertBit 14 3 true) = -(r 1 * e 24) ∧ z1Val r e 0 (insertBit 7 3 true) = -(r 1 * e 13) ∧
      z1Val r e 0 (insertBit 11 3 true) = -(r 1 * e 23) := fun e ↦
    ⟨by rw [z1Val_at_w4 r e 13 3 1 (by decide), hL1_1], z1Val_at_some r e 12 3 25 (by decide),
     z1Val_at_some r e 5 3 13 (by decide), z1Val_at_some r e 9 3 23 (by decide),
     by rw [z1Val_at_w4 r e 14 3 0 (by decide), hL1_0], by rw [z1Val_at_w4 r e 7 3 4 (by decide), hL1_4],
     by rw [z1Val_at_w4 r e 11 3 2 (by decide), hL1_2]⟩
  have hz4 : ∀ e, z1Val r e 0 (insertBit 13 4 true) = -(r 1 * e 23) ∧ z1Val r e 0 (insertBit 12 4 true) = e 25 ∧
      z1Val r e 0 (insertBit 5 4 true) = e 20 ∧ z1Val r e 0 (insertBit 9 4 true) = e 23 ∧
      z1Val r e 0 (insertBit 14 4 true) = -(r 1 * e 24) ∧ z1Val r e 0 (insertBit 7 4 true) = -(r 1 * e 20) ∧
      z1Val r e 0 (insertBit 11 4 true) = -(r 1 * e 23) := fun e ↦
    ⟨by rw [z1Val_at_w4 r e 13 4 1 (by decide), hL1_1], z1Val_at_some r e 12 4 25 (by decide),
     z1Val_at_some r e 5 4 20 (by decide), z1Val_at_some r e 9 4 23 (by decide),
     by rw [z1Val_at_w4 r e 14 4 0 (by decide), hL1_0], by rw [z1Val_at_w4 r e 7 4 3 (by decide), hL1_3],
     by rw [z1Val_at_w4 r e 11 4 2 (by decide), hL1_2]⟩
  -- Step 6: `U_0 = U_1` kills `c12 = c13 = 0` and `(3 ≤ n → c123 = 0)` UNCONDITIONALLY, plus `(1 - (-r 1)^(n-1)) * c1 = 0`!
  have hne_pow : ∀ k : ℕ, (-r 1) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (neg_ne_zero.mpr hr1)
  have hU01_eq : ∀ (x11 x18 : K),
      (1 - (-r 1) ^ (n - 1)) * c1 * (-r 1) ^ (n - 1) +
      c12 * x11 * (-r 1) ^ (n - 2) + c13 * x18 * (-r 1) ^ (n - 2) +
      (if 3 ≤ n then c123 * x11 * x18 * (-r 1) ^ (n - 3) else 0) = 0 := by
    intro x11 x18
    let e : Fin 26 → K := fun k ↦ if k = 23 then 1 else if k = 11 then x11 else if k = 18 then x18 else 0
    have h := hadj 0 (by decide) e
    rw [show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide, hPhi] at h
    simp only [eval_phiZ3, vtxBit_vtx, hz0, hz1, e] at h
    norm_num at h
    rw [hd1_eq] at h
    have hkill : (r 1)⁻¹ * (-r 1) ^ (n - 1) * c1 * -r 1 = -(-r 1) ^ (n - 1) * c1 := by field_simp [hr1]
    by_cases h3 : 3 ≤ n
    · simp only [h3, ↓reduceIte] at h ⊢
      linear_combination h - (-r 1) ^ (n - 1) * hkill
    · simp only [h3, ↓reduceIte] at h ⊢
      linear_combination h - (-r 1) ^ (n - 1) * hkill
  have hc1_fac : (1 - (-r 1) ^ (n - 1)) * c1 = 0 := by
    have h := hU01_eq 0 0
    simp only [mul_zero, zero_mul, add_zero, ite_self] at h
    exact (mul_eq_zero.mp h).resolve_right (hne_pow _)
  have hc12 : c12 = 0 := by
    have h := hU01_eq 1 0
    simp only [hc1_fac, mul_one, mul_zero, zero_mul, add_zero, zero_add, ite_self] at h
    exact (mul_eq_zero.mp h).resolve_right (hne_pow _)
  have hc13 : c13 = 0 := by
    have h := hU01_eq 0 1
    simp only [hc1_fac, mul_one, mul_zero, zero_mul, add_zero, zero_add, ite_self] at h
    exact (mul_eq_zero.mp h).resolve_right (hne_pow _)
  have hc123 : 3 ≤ n → c123 = 0 := fun h3 ↦ by
    have h := hU01_eq 1 1
    simp only [h3, ↓reduceIte, hc1_fac, hc12, hc13, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (hne_pow _)
  have hd12_0 : d12 = 0 := by rw [hd12_eq, hc12, mul_zero]
  have hd13_0 : d13 = 0 := by rw [hd13_eq, hc13, mul_zero]
  have hd123_0 : 3 ≤ n → d123 = 0 := fun h3 ↦ by rw [hd123_eq h3, hc123 h3, mul_zero]
  -- Simplified `Phi` with `c12 = c13 = c123 = d12 = d13 = d123 = 0`!
  have hPhi_red : Phi = phiZ3 (vtx 13) (vtx 12) (vtx 5) (vtx 9) (vtx 14) (vtx 7) (vtx 11) n
      c0 c1 c2 c3 0 0 c23 0 d1 d2 d3 0 0 d23 0 := by
    rw [hPhi]; unfold phiZ3
    rw [hc12, hc13, hd12_0, hd13_0]
    by_cases h3 : 3 ≤ n
    · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, hc123 h3, hd123_0 h3]
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]
  -- Step 7: Kill `c1 = c2 = c3 = c23 = 0` (split `(-r 1)^(n-1) = 1` vs `≠ 1`)!
  have hc1234 : c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c23 = 0 := by
    by_cases hsign : (-r 1) ^ (n - 1) = 1
    · -- Case 2 (`(-r 1)^(n-1) = 1`): 4 pure-square order-`(2n - 1)` witnesses kill `c1, c3, c23, c2`!
      have hd1_s : d1 = (r 1)⁻¹ * c1 := by rw [hd1_eq, hsign, mul_one]
      have hd2_s : d2 = (r 1)⁻¹ * c2 := by rw [hd2_eq, hsign, mul_one]
      have hd3_s : d3 = (r 1)⁻¹ * c3 := by rw [hd3_eq, hsign, mul_one]
      have hpow2 : (-r 1) ^ (n - 2) = -(r 1)⁻¹ := pow_sub_two_of_neg_pow_eq_one hr1 hn2 hsign
      have hd23_s : d23 = -(r 1)⁻¹ ^ 2 * c23 := by rw [hd23_eq, hpow2]; ring
      -- `pderiv (vtx 13) Phi` agrees on `(U_0, U_1)` AND across `(U_2, U_3, U_4)`!
      have hpd13_01 : ∀ e : Fin 26 → K,
          eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) 0 true)) (pderiv (vtx 13) Phi) =
          eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) 1 true)) (pderiv (vtx 13) Phi) := fun e ↦ by
        rw [hPhi_red, eval_pderiv_vSZ_phiZ3 _ hdist n, eval_pderiv_vSZ_phiZ3 _ hdist n]
        simp only [vtxBit_vtx, hz0, hz1, hd1_s]
        have h1 : ∀ x : K, c1 * x + (r 1)⁻¹ * c1 * -(r 1 * x) = 0 := fun x ↦ by field_simp [hr1]; ring
        rw [h1 (e 23), h1 (e 24)]
        simp only [zero_mul, add_zero, zero_add, ite_self]
      have hpd13_234 : ∀ (a : Fin 5), 2 ≤ a.1 → ∀ e : Fin 26 → K,
          eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) a true)) (pderiv (vtx 13) Phi) =
            c0 * ((n : K) * (-(r 1 * e 23)) ^ (n - 1)) +
            (c1 * e 25 + d1 * -(r 1 * e 24)) * (((n - 1 : ℕ) : K) * (-(r 1 * e 23)) ^ (n - 2)) := by
        intro a ha e
        rw [hPhi_red, eval_pderiv_vSZ_phiZ3 _ hdist n]
        have h2 : ∀ x : K, c2 * x + (r 1)⁻¹ * c2 * -(r 1 * x) = 0 := fun x ↦ by field_simp [hr1]; ring
        have h3 : ∀ x : K, c3 * x + (r 1)⁻¹ * c3 * -(r 1 * x) = 0 := fun x ↦ by field_simp [hr1]; ring
        have h23 : ∀ x y : K, c23 * x * y + -(r 1)⁻¹ ^ 2 * c23 * -(r 1 * x) * -(r 1 * y) = 0 := fun x y ↦ by
          field_simp [hr1]; ring
        have hac : a = 2 ∨ a = 3 ∨ a = 4 := by revert a ha; decide
        rcases hac with rfl | rfl | rfl
        · simp only [vtxBit_vtx, hz2, hd2_s, hd3_s, hd23_s, zero_mul, mul_zero, add_zero, zero_add, ite_self, h2, h3, h23]
        · simp only [vtxBit_vtx, hz3, hd2_s, hd3_s, hd23_s, zero_mul, mul_zero, add_zero, zero_add, ite_self, h2, h3, h23]
        · simp only [vtxBit_vtx, hz4, hd2_s, hd3_s, hd23_s, zero_mul, mul_zero, add_zero, zero_add, ite_self, h2, h3, h23]
      -- Reduced `eval_ord2n1_diff` with `q = 1` (`lagW3 1 = vtx 13`) cancelled identically!
      have hpd14 : ∀ g : Vertex 4 → K, eval g (pderiv (vtx 14) Phi) = d1 * g (vtx 13) ^ (n - 1) := fun g ↦ by
        rw [hPhi_red, pderiv_b1_phiZ3 hdist]; simp
      have hpd7 : ∀ g : Vertex 4 → K, eval g (pderiv (vtx 7) Phi) =
          d2 * g (vtx 13) ^ (n - 1) + d23 * g (vtx 11) * g (vtx 13) ^ (n - 2) := fun g ↦ by
        rw [hPhi_red, pderiv_b2_phiZ3 hdist]; simp
      have hpd11 : ∀ g : Vertex 4 → K, eval g (pderiv (vtx 11) Phi) =
          d3 * g (vtx 13) ^ (n - 1) + d23 * g (vtx 7) * g (vtx 13) ^ (n - 2) := fun g ↦ by
        rw [hPhi_red, pderiv_b3_phiZ3 hdist]; simp
      have hlow_eval : ∀ (j : Fin 5) (e : Fin 26 → K), eval (lowAssign e j) Phi =
          c0 * lowAssign e j (vtx 13) ^ n +
          c1 * lowAssign e j (vtx 12) * lowAssign e j (vtx 13) ^ (n - 1) +
          c2 * lowAssign e j (vtx 5) * lowAssign e j (vtx 13) ^ (n - 1) +
          c3 * lowAssign e j (vtx 9) * lowAssign e j (vtx 13) ^ (n - 1) +
          c23 * lowAssign e j (vtx 5) * lowAssign e j (vtx 9) * lowAssign e j (vtx 13) ^ (n - 2) +
          d1 * lowAssign e j (vtx 14) * lowAssign e j (vtx 13) ^ (n - 1) +
          d2 * lowAssign e j (vtx 7) * lowAssign e j (vtx 13) ^ (n - 1) +
          d3 * lowAssign e j (vtx 11) * lowAssign e j (vtx 13) ^ (n - 1) +
          d23 * lowAssign e j (vtx 7) * lowAssign e j (vtx 11) * lowAssign e j (vtx 13) ^ (n - 2) := fun j e ↦ by
        rw [hPhi_red, eval_phiZ3]; simp only [zero_mul, add_zero, ite_self]
      have hlow0 : ∀ e : Fin 26 → K, lowAssign e 0 (vtx 13) = e 24 ∧ lowAssign e 0 (vtx 12) = e 22 ∧ lowAssign e 0 (vtx 5) = e 10 ∧
          lowAssign e 0 (vtx 9) = e 17 ∧ lowAssign e 0 (vtx 14) = e 25 ∧ lowAssign e 0 (vtx 7) = e 14 ∧ lowAssign e 0 (vtx 11) = e 21 := fun e ↦
        ⟨lowAssign_at_some e 0 13 24 (by decide), lowAssign_at_some e 0 12 22 (by decide), lowAssign_at_some e 0 5 10 (by decide),
         lowAssign_at_some e 0 9 17 (by decide), lowAssign_at_some e 0 14 25 (by decide), lowAssign_at_some e 0 7 14 (by decide),
         lowAssign_at_some e 0 11 21 (by decide)⟩
      have hlow1 : ∀ e : Fin 26 → K, lowAssign e 1 (vtx 13) = e 23 ∧ lowAssign e 1 (vtx 12) = e 22 ∧ lowAssign e 1 (vtx 5) = e 9 ∧
          lowAssign e 1 (vtx 9) = e 16 ∧ lowAssign e 1 (vtx 14) = e 25 ∧ lowAssign e 1 (vtx 7) = e 13 ∧ lowAssign e 1 (vtx 11) = e 20 := fun e ↦
        ⟨lowAssign_at_some e 1 13 23 (by decide), lowAssign_at_some e 1 12 22 (by decide), lowAssign_at_some e 1 5 9 (by decide),
         lowAssign_at_some e 1 9 16 (by decide), lowAssign_at_some e 1 14 25 (by decide), lowAssign_at_some e 1 7 13 (by decide),
         lowAssign_at_some e 1 11 20 (by decide)⟩
      have hlow2 : ∀ e : Fin 26 → K, lowAssign e 2 (vtx 13) = e 23 ∧ lowAssign e 2 (vtx 12) = e 22 ∧ lowAssign e 2 (vtx 5) = e 9 ∧
          lowAssign e 2 (vtx 9) = e 16 ∧ lowAssign e 2 (vtx 14) = e 24 ∧ lowAssign e 2 (vtx 7) = e 11 ∧ lowAssign e 2 (vtx 11) = e 18 := fun e ↦
        ⟨lowAssign_at_some e 2 13 23 (by decide), lowAssign_at_some e 2 12 22 (by decide), lowAssign_at_some e 2 5 9 (by decide),
         lowAssign_at_some e 2 9 16 (by decide), lowAssign_at_some e 2 14 24 (by decide), lowAssign_at_some e 2 7 11 (by decide),
         lowAssign_at_some e 2 11 18 (by decide)⟩
      have hlow3 : ∀ e : Fin 26 → K, lowAssign e 3 (vtx 13) = e 20 ∧ lowAssign e 3 (vtx 12) = e 19 ∧ lowAssign e 3 (vtx 5) = e 5 ∧
          lowAssign e 3 (vtx 9) = e 16 ∧ lowAssign e 3 (vtx 14) = e 21 ∧ lowAssign e 3 (vtx 7) = e 7 ∧ lowAssign e 3 (vtx 11) = e 18 := fun e ↦
        ⟨lowAssign_at_some e 3 13 20 (by decide), lowAssign_at_some e 3 12 19 (by decide), lowAssign_at_some e 3 5 5 (by decide),
         lowAssign_at_some e 3 9 16 (by decide), lowAssign_at_some e 3 14 21 (by decide), lowAssign_at_some e 3 7 7 (by decide),
         lowAssign_at_some e 3 11 18 (by decide)⟩
      have hlow4 : ∀ e : Fin 26 → K, lowAssign e 4 (vtx 13) = e 13 ∧ lowAssign e 4 (vtx 12) = e 12 ∧ lowAssign e 4 (vtx 5) = e 5 ∧
          lowAssign e 4 (vtx 9) = e 9 ∧ lowAssign e 4 (vtx 14) = e 14 ∧ lowAssign e 4 (vtx 7) = e 7 ∧ lowAssign e 4 (vtx 11) = e 11 := fun e ↦
        ⟨lowAssign_at_some e 4 13 13 (by decide), lowAssign_at_some e 4 12 12 (by decide), lowAssign_at_some e 4 5 5 (by decide),
         lowAssign_at_some e 4 9 9 (by decide), lowAssign_at_some e 4 14 14 (by decide), lowAssign_at_some e 4 7 7 (by decide),
         lowAssign_at_some e 4 11 11 (by decide)⟩
      -- Helper for `ord2n1_diff` on pair `(i₀, i₁)` with `q = 1` cancelled:
      have hord_diff : ∀ (i₀ i₁ : Fin 5),
          (i₀ = 0 ∧ i₁ = 1) ∨ (2 ≤ i₀.1 ∧ 2 ≤ i₁.1) →
          ∀ (idx : Fin 26), isUsedIdx Z023 idx = false →
          vtx5 (initBit idx) i₀ = false → vtx5 (initBit idx) i₁ = false →
          ∀ (e : Fin 26 → K),
          let term (i : Fin 5) (e' : Fin 26 → K) : K :=
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) i true)) (pderiv (vtx 14) Phi) * eval (lowAssign e' (i.succAbove 0)) Phi +
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) i true)) (pderiv (vtx 11) Phi) * eval (lowAssign e' (i.succAbove 2)) Phi +
            eval (fun v ↦ z1Val r e' 0 (insertBit (vtxBit v) i true)) (pderiv (vtx 7) Phi) * eval (lowAssign e' (i.succAbove 3)) Phi
          (term i₀ e - term i₁ e) - (term i₀ (Function.update e idx 0) - term i₁ (Function.update e idx 0)) = 0 := by
        intro i₀ i₁ hpair idx hidx hb0 hb1 e
        have hagree : ∀ v, inSZ Z023 v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true := by
          intro v hv
          have hv13 : vtxBit v = 13 := by
            have : ∀ b : Fin 16, inSZ Z023 (vtx b) → b = 13 := by decide
            exact this (vtxBit v) (by rwa [vtx_vtxBit])
          rw [hv13]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨h20, h21⟩
          · decide
          · have : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → insertBit 13 a true = insertBit 13 b true := by decide
            exact this i₀ i₁ h20 h21
        have h := eval_ord2n1_diff_eq_zero hP hc h0 hg hn2 hIH hagree hidx hb0 hb1 e
        simp only [eval_order2nSub1Poly, Fin.sum_univ_four, Fin.isValue,
          show lagW3 0 = vtx 14 by decide, show lagW3 1 = vtx 13 by decide,
          show lagW3 2 = vtx 11 by decide, show lagW3 3 = vtx 7 by decide] at h
        rcases hpair with ⟨rfl, rfl⟩ | ⟨h20, h21⟩
        · rw [show (0 : Fin 5).succAbove 1 = 2 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
              hpd13_01 e, hpd13_01 (Function.update e idx 0)] at h
          linear_combination h
        · have hs1 : ∀ a : Fin 5, 2 ≤ a.1 → a.succAbove 1 = 1 := by decide
          rw [hs1 i₀ h20, hs1 i₁ h21, hpd13_234 i₀ h20 e, hpd13_234 i₁ h21 e,
              hpd13_234 i₀ h20 (Function.update e idx 0), hpd13_234 i₁ h21 (Function.update e idx 0)] at h
          linear_combination h
      -- **Witness 1 (kills `c1 = 0`):** pair `(0, 1)`, kill `idx = 22`, `e = {22: 1, 23: 1}`!
      have hc1 : c1 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 22 ∨ k = 23 then 1 else 0
        have h := hord_diff 0 1 (Or.inl ⟨rfl, rfl⟩) 22 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 2 = 3 by decide,
            show (0 : Fin 5).succAbove 3 = 4 by decide,
            show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 2 = 3 by decide,
            show (1 : Fin 5).succAbove 3 = 4 by decide] at h
        simp only [hpd14, hpd7, hpd11, hlow_eval, vtxBit_vtx,
          hz0, hz1, hlow0, hlow1, hlow3, hlow4, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, hd1_s, hsign] at h
        field_simp [hr1] at h
        have : c1 * c1 = 0 := by linear_combination h
        exact mul_self_eq_zero.mp this
      have hd1_0 : d1 = 0 := by rw [hd1_s, hc1, mul_zero]
      -- **Witness 2 (kills `c3 = 0`):** pair `(2, 3)`, kill `idx = 16`, `e = {16: 1, 23: 1}`!
      have hc3 : c3 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 16 ∨ k = 23 then 1 else 0
        have h := hord_diff 2 3 (Or.inr ⟨by decide, by decide⟩) 16 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 2 = 3 by decide,
            show (2 : Fin 5).succAbove 3 = 4 by decide,
            show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
            show (3 : Fin 5).succAbove 3 = 4 by decide] at h
        simp only [hpd14, hpd7, hpd11, hlow_eval, vtxBit_vtx,
          hz2, hz3, hlow0, hlow2, hlow3, hlow4, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, hc1, hd1_0, hd3_s, hsign] at h
        field_simp [hr1] at h
        have : c3 * c3 = 0 := by linear_combination -h
        exact mul_self_eq_zero.mp this
      have hd3_0 : d3 = 0 := by rw [hd3_s, hc3, mul_zero]
      -- **Witness 3 (kills `c23 = 0`):** pair `(2, 3)`, kill `idx = 16`, `e = {5: 1, 13: 1, 16: 1, 20: 1, 23: 1}`!
      have hc23 : c23 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 5 ∨ k = 13 ∨ k = 16 ∨ k = 20 ∨ k = 23 then 1 else 0
        have h := hord_diff 2 3 (Or.inr ⟨by decide, by decide⟩) 16 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 2 = 3 by decide,
            show (2 : Fin 5).succAbove 3 = 4 by decide,
            show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
            show (3 : Fin 5).succAbove 3 = 4 by decide] at h
        simp only [hpd14, hpd7, hpd11, hlow_eval, vtxBit_vtx,
          hz2, hz3, hlow0, hlow2, hlow3, hlow4, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
          hc1, hd1_0, hc3, hd3_0, hd23_s, hpow2] at h
        field_simp [hr1] at h
        have : c23 * c23 = 0 := by linear_combination -h
        exact mul_self_eq_zero.mp this
      have hd23_0 : d23 = 0 := by rw [hd23_s, hc23, mul_zero]
      -- **Witness 4 (kills `c2 = 0`):** pair `(3, 4)`, kill `idx = 5`, `e = {5: 1, 13: 1, 23: 1}`!
      have hc2 : c2 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 5 ∨ k = 13 ∨ k = 23 then 1 else 0
        have h := hord_diff 3 4 (Or.inr ⟨by decide, by decide⟩) 5 (by decide) (by decide) (by decide) e
        dsimp only at h
        rw [show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
            show (3 : Fin 5).succAbove 3 = 4 by decide,
            show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 2 = 2 by decide,
            show (4 : Fin 5).succAbove 3 = 3 by decide] at h
        simp only [hpd14, hpd7, hpd11, hlow_eval, vtxBit_vtx,
          hz3, hz4, hlow0, hlow2, hlow3, hlow4, Function.update_apply, e] at h
        norm_num at h
        simp only [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
          hc1, hd1_0, hc3, hd3_0, hc23, hd23_0, hd2_s, hsign] at h
        field_simp [hr1] at h
        have : c2 * c2 = 0 := by linear_combination h
        exact mul_self_eq_zero.mp this
      exact ⟨hc1, hc2, hc3, hc23⟩
    · -- Case 1 (`(-r 1)^(n-1) ≠ 1`): Order-`n` `U_0 = U_1`, `U_2 = U_3`, `U_3 = U_4` kill `c1, c3, c23, c2`!
      have hfne : 1 - (-r 1) ^ (n - 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hsign)
      have hc1 : c1 = 0 := (mul_eq_zero.mp hc1_fac).resolve_left hfne
      have hd1_0 : d1 = 0 := by rw [hd1_eq, hc1, mul_zero]
      have hp1 : (r 1)⁻¹ * (-r 1) ^ (n - 1) * (-r 1) = -(-r 1) ^ (n - 1) := by field_simp [hr1]
      have hp2 : (r 1)⁻¹ * (-r 1) ^ (n - 2) * (-r 1) ^ 2 = -(-r 1) ^ (n - 1) := by
        have hstep : (-r 1) ^ (n - 2) * (-r 1) = (-r 1) ^ (n - 1) := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        calc (r 1)⁻¹ * (-r 1) ^ (n - 2) * (-r 1) ^ 2
            = (r 1)⁻¹ * ((-r 1) ^ (n - 2) * (-r 1)) * (-r 1) := by ring
          _ = (r 1)⁻¹ * (-r 1) ^ (n - 1) * (-r 1) := by rw [hstep]
          _ = -(-r 1) ^ (n - 1) := hp1
      have hc3 : c3 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 23 then 1 else 0
        have h := hadj 2 (by decide) e
        rw [show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide, hPhi_red] at h
        simp only [eval_phiZ3, vtxBit_vtx, hz2, hz3, e] at h
        norm_num at h
        simp only [hc1, hd1_0, hd3_eq, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self] at h
        have h' : (1 - (-r 1) ^ (n - 1)) * (c3 * (-r 1) ^ (n - 1)) = 0 := by
          linear_combination -h - c3 * (-r 1) ^ (n - 1) * hp1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hfne)).resolve_right (hne_pow _)
      have hd3_0 : d3 = 0 := by rw [hd3_eq, hc3, mul_zero]
      have hc23 : c23 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 23 ∨ k = 13 then 1 else 0
        have h := hadj 2 (by decide) e
        rw [show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide, hPhi_red] at h
        simp only [eval_phiZ3, vtxBit_vtx, hz2, hz3, e] at h
        norm_num at h
        simp only [hc1, hd1_0, hc3, hd3_0, hd23_eq, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self] at h
        have h' : (1 - (-r 1) ^ (n - 1)) * (c23 * (-r 1) ^ (n - 2)) = 0 := by
          linear_combination -h - c23 * (-r 1) ^ (n - 2) * hp2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hfne)).resolve_right (hne_pow _)
      have hd23_0 : d23 = 0 := by rw [hd23_eq, hc23, mul_zero]
      have hc2 : c2 = 0 := by
        let e : Fin 26 → K := fun k ↦ if k = 23 ∨ k = 13 then 1 else 0
        have h := hadj 3 (by decide) e
        rw [show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide, hPhi_red] at h
        simp only [eval_phiZ3, vtxBit_vtx, hz3, hz4, e] at h
        norm_num at h
        simp only [hc1, hd1_0, hc3, hd3_0, hc23, hd23_0, hd2_eq, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_self] at h
        have h' : (1 - (-r 1) ^ (n - 1)) * (c2 * (-r 1) ^ (n - 1)) = 0 := by
          linear_combination h - c2 * (-r 1) ^ (n - 1) * hp1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hfne)).resolve_right (hne_pow _)
      exact ⟨hc1, hc2, hc3, hc23⟩
  -- Finish: `Phi = C c0 * X (vtx 13) ^ n`, which has `degreeOf v = 0` for all `v ∉ S_Z`!
  obtain ⟨hc1, hc2, hc3, hc23⟩ := hc1234
  have hPhi_pure : Phi = C c0 * X (vtx 13) ^ n := by
    rw [hPhi_red]; unfold phiZ3
    rw [hd1_eq, hd2_eq, hd3_eq, hd23_eq, hc1, hc2, hc3, hc23]
    simp
  intro v hv
  rw [hPhi_pure]
  have hne : v ≠ vtx 13 := fun h ↦ hv (h.symm ▸ (by decide : inSZ Z023 (vtx 13)))
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact (degreeOf_pow_le v _ _).trans (by rw [degreeOf_X, ite_eq_right hne, mul_zero])

end OrbitZ023

end IntegrableSystems.BHCC.ZeroGradAllDeg
