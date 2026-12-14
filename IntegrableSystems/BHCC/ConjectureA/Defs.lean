module

public import IntegrableSystems.BHCC.IrreducibleConverse4
public import IntegrableSystems.BHCC.Consistent5Cross
public import IntegrableSystems.BHCC.ConstantLayerConsequence

/-!
# Conjecture A: the 16-dimensional bracket-product span

This file defines the 16-dimensional bracket-product span associated with a 2-dimensional
`𝔽₂`-subspace `H ⊂ (ℤ/2)⁴` (four cosets of size four, each carrying its 2-dimensional space of
4-point bracket products `(X a - X b)(X c - X d)`), matching `docs/conjectures/routes/a-bracket-span.md`,
and proves its core structural properties over any field `K`:

* `IsSubspace2D`, `CosetDecomp`, `cosetBasis`, `bracketPoly`, `MemBracketSpan`;
* independence of the span from the choice of coset decomposition (`memBracketSpan_iff_of_decomp`);
* multiaffinity (`degreeOf_le_one_of_memBracketSpan`, `multiAffine4_of_memBracketSpan`);
* coset-wise translation invariance (`polyFn_add_cosetShift`, `slope4_add_cosetShift`,
  `solveDet4_add_cosetShift`) and invisibility of different-coset equalities
  (`exists_eq_of_not_sameCoset`);
* full support of every nonzero member (`mem_vars_of_memBracketSpan_ne_zero`);
* irreducibility consequences: no linear difference divides `P` (`not_dvd_sub_of_irreducible`),
  `slope4` never vanishes identically on `{f a = f b}` (`exists_slope4_ne_zero_on_eq`),
  non-top coset collapse (`solve4_update_eq_of_sameCoset_eq`), lower-facet extension
  (`exists_slope4_ne_zero_of_fixed_facet`), and the 3-matching non-collapse lemma
  (`not_all_three_matchings_collapse`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConjectureA

open Function MvPolynomial

/-! ## Local `MvPolynomial` helper lemmas -/

section MvPolyHelpers

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- `aeval` depends only on the values on `p.vars`. -/
theorem aeval_eq_of_eq_on_vars [DecidableEq σ] {f g : σ → S} {p : MvPolynomial σ R}
    (h : ∀ v ∈ p.vars, f v = g v) : aeval f p = aeval g p := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvp : v ∈ p.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_eq_sup]
    intro h0
    have hle := Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) hd
    rw [h0] at hle
    exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero hle)
  rw [h v hvp]

/-- `eval` depends only on the values on `p.vars`. -/
theorem eval_eq_of_eq_on_vars [DecidableEq σ] {f g : σ → R} {p : MvPolynomial σ R}
    (h : ∀ v ∈ p.vars, f v = g v) : MvPolynomial.eval f p = MvPolynomial.eval g p := by
  simpa using aeval_eq_of_eq_on_vars (R := R) (S := R) h

/-- Composition of two `aeval` maps. -/
theorem aeval_comp_aeval {τ : Type*} (g : τ → S) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) :
    aeval g (aeval f p) = aeval (fun v ↦ aeval g (f v)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]

/-- Evaluation of an `aeval` substitution. -/
theorem eval_aeval_eq {τ : Type*} (g : τ → R) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) :
    MvPolynomial.eval g (aeval f p) = MvPolynomial.eval (fun v ↦ MvPolynomial.eval g (f v)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]

end MvPolyHelpers

/-! ## 2-dimensional subspaces of `(ℤ/2)⁴` and coset decompositions -/

/-- Pointwise XOR on `Cube.Vertex 4 = Fin 4 → Bool`. -/
def vxor (u v : Cube.Vertex 4) : Cube.Vertex 4 := fun i ↦ xor (u i) (v i)

/-- The zero vertex `0000` of the 4-cube. -/
def vzero : Cube.Vertex 4 := fun _ ↦ false

theorem vxor_self (u : Cube.Vertex 4) : vxor u u = vzero := by
  funext i; simp [vxor, vzero]

theorem vxor_comm (u v : Cube.Vertex 4) : vxor u v = vxor v u := by
  funext i; simp [vxor, Bool.xor_comm]

theorem vxor_assoc (u v w : Cube.Vertex 4) : vxor (vxor u v) w = vxor u (vxor v w) := by
  funext i; simp [vxor]

theorem vxor_vzero (u : Cube.Vertex 4) : vxor u vzero = u := by
  funext i; simp [vxor, vzero]

theorem vxor_cancel_left (u v : Cube.Vertex 4) : vxor u (vxor u v) = v := by
  funext i; simp [vxor]

theorem vxor_eq_vzero_iff (u v : Cube.Vertex 4) : vxor u v = vzero ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    simp [vxor, vzero] at hi
    exact hi
  · rintro rfl; exact vxor_self u

/-- `H` is a 2-dimensional `𝔽₂`-subspace of `Cube.Vertex 4 ≅ (ℤ/2)⁴`. -/
def IsSubspace2D (H : Finset (Cube.Vertex 4)) : Prop :=
  vzero ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, vxor u v ∈ H) ∧ H.card = 4

instance : DecidablePred IsSubspace2D := fun H ↦ by
  unfold IsSubspace2D; infer_instance

/-- A labelled coset partition of `Cube.Vertex 4` into the four cosets of `H`,
with `top4V` placed at `(3, 3)`. -/
structure CosetDecomp (H : Finset (Cube.Vertex 4)) where
  /-- `vtx r s` is the `s`-th vertex of the `r`-th coset. -/
  vtx : Fin 4 → Fin 4 → Cube.Vertex 4
  /-- All 16 vertices are distinct. -/
  inj : Function.Injective (fun p : Fin 4 × Fin 4 ↦ vtx p.1 p.2)
  /-- Vertices in the same row lie in the same coset of `H`. -/
  same_coset : ∀ r s₁ s₂, vxor (vtx r s₁) (vtx r s₂) ∈ H
  /-- The top vertex is `(3, 3)`. -/
  top_eq : vtx 3 3 = top4V

namespace CosetDecomp

variable {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)

theorem vtx_inj {r₁ r₂ s₁ s₂ : Fin 4} (h : D.vtx r₁ s₁ = D.vtx r₂ s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  have := D.inj (a₁ := (r₁, s₁)) (a₂ := (r₂, s₂)) h
  exact Prod.mk.inj this

theorem vtx_ne_of_ne {r₁ r₂ s₁ s₂ : Fin 4} (h : (r₁, s₁) ≠ (r₂, s₂)) : D.vtx r₁ s₁ ≠ D.vtx r₂ s₂ :=
  fun heq ↦ h (D.inj heq)

theorem vtx_surj : Function.Surjective (fun p : Fin 4 × Fin 4 ↦ D.vtx p.1 p.2) :=
  ((Fintype.bijective_iff_injective_and_card (fun p : Fin 4 × Fin 4 ↦ D.vtx p.1 p.2)).mpr
    ⟨D.inj, by decide⟩).2

/-- The bijection `Fin 4 × Fin 4 ≃ Cube.Vertex 4` given by `D`. -/
noncomputable def equiv : Fin 4 × Fin 4 ≃ Cube.Vertex 4 :=
  Equiv.ofBijective (fun p ↦ D.vtx p.1 p.2) ⟨D.inj, D.vtx_surj⟩

/-- The coset index `r ∈ Fin 4` of a vertex `v`. -/
noncomputable def cosetOf (v : Cube.Vertex 4) : Fin 4 := (D.equiv.symm v).1

/-- The position `s ∈ Fin 4` of a vertex `v` within its coset. -/
noncomputable def posOf (v : Cube.Vertex 4) : Fin 4 := (D.equiv.symm v).2

theorem vtx_cosetOf_posOf (v : Cube.Vertex 4) : D.vtx (D.cosetOf v) (D.posOf v) = v :=
  D.equiv.apply_symm_apply v

theorem cosetOf_vtx (r s : Fin 4) : D.cosetOf (D.vtx r s) = r := by
  change (D.equiv.symm (D.equiv (r, s))).1 = r
  simp

theorem posOf_vtx (r s : Fin 4) : D.posOf (D.vtx r s) = s := by
  change (D.equiv.symm (D.equiv (r, s))).2 = s
  simp

theorem cosetOf_top4V : D.cosetOf top4V = 3 := by
  rw [← D.top_eq, D.cosetOf_vtx]

theorem posOf_top4V : D.posOf top4V = 3 := by
  rw [← D.top_eq, D.posOf_vtx]

/-- Two vertices lie in the same coset of `H` iff they have the same `cosetOf` index. -/
theorem vxor_mem_iff (hH : IsSubspace2D H) (u v : Cube.Vertex 4) :
    vxor u v ∈ H ↔ D.cosetOf u = D.cosetOf v := by
  constructor
  · intro huv
    set r := D.cosetOf u
    have hu : D.vtx r (D.posOf u) = u := D.vtx_cosetOf_posOf u
    let g : Fin 4 → Cube.Vertex 4 := fun s ↦ vxor u (D.vtx r s)
    have hginj : Function.Injective g := fun s₁ s₂ hs ↦ by
      have : D.vtx r s₁ = D.vtx r s₂ := by
        have := congrArg (vxor u) hs
        simpa [g, vxor_cancel_left] using this
      exact (D.vtx_inj this).2
    have hgmem : ∀ s, g s ∈ H := fun s ↦ by
      change vxor u (D.vtx r s) ∈ H
      rw [← hu]; exact D.same_coset r (D.posOf u) s
    have hsub : Finset.univ.image g ⊆ H := Finset.image_subset_iff.mpr fun s _ ↦ hgmem s
    have hcard : (Finset.univ.image g).card = H.card := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin, hH.2.2]
    have heq : Finset.univ.image g = H := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [← heq, Finset.mem_image] at huv
    obtain ⟨s, -, hs⟩ := huv
    have hv : D.vtx r s = v := by
      have := congrArg (vxor u) hs
      simpa [g, vxor_cancel_left] using this
    rw [← hv, D.cosetOf_vtx]
  · intro heq
    rw [← D.vtx_cosetOf_posOf u, ← D.vtx_cosetOf_posOf v, heq]
    exact D.same_coset _ _ _

/-- Permuting the 4 cosets (keeping coset `3` fixed) and the 4 elements of each coset
(keeping `top4V` at `(3, 3)`) produces another `CosetDecomp H`. -/
def permute (π : Equiv.Perm (Fin 4)) (hπ3 : π 3 = 3)
    (σ : Fin 4 → Equiv.Perm (Fin 4)) (hσ3 : σ 3 3 = 3) : CosetDecomp H where
  vtx r s := D.vtx (π r) (σ r s)
  inj := fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h ↦ by
    obtain ⟨hr, hs⟩ := D.vtx_inj h
    have hr' : r₁ = r₂ := π.injective hr
    subst hr'
    exact Prod.ext rfl ((σ r₁).injective hs)
  same_coset r s₁ s₂ := D.same_coset (π r) (σ r s₁) (σ r s₂)
  top_eq := by simp [hπ3, hσ3, D.top_eq]

end CosetDecomp

/-! ## The 16-dimensional bracket-product span -/

section BracketSpan

variable {K : Type*} [Field K]

/-- The two basis bracket polynomials of a 4-point coset `q : Fin 4 → Cube.Vertex 4`:
`B₀ = (X q₀ - X q₁)(X q₂ - X q₃)` and `B₁ = (X q₀ - X q₂)(X q₁ - X q₃)`. -/
noncomputable def cosetBasis (q : Fin 4 → Cube.Vertex 4) (b : Fin 2) :
    MvPolynomial (Cube.Vertex 4) K :=
  match b with
  | 0 => (X (q 0) - X (q 1)) * (X (q 2) - X (q 3))
  | 1 => (X (q 0) - X (q 2)) * (X (q 1) - X (q 3))

/-- The product of one basis bracket polynomial per coset for a choice `e : Fin 4 → Fin 2`. -/
noncomputable def bracketProd {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (e : Fin 4 → Fin 2) : MvPolynomial (Cube.Vertex 4) K :=
  ∏ r : Fin 4, cosetBasis (D.vtx r) (e r)

/-- A polynomial in the 16-dimensional bracket-product span with coefficients `c`. -/
noncomputable def bracketPoly {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (c : (Fin 4 → Fin 2) → K) : MvPolynomial (Cube.Vertex 4) K :=
  ∑ e : Fin 4 → Fin 2, C (c e) * bracketProd D e

/-- Membership in the 16-dimensional bracket-product span of a 2D subspace `H ⊂ (ℤ/2)⁴`:
`P` is a `K`-linear combination of products of one bracket polynomial per coset of `H`. -/
def MemBracketSpan (H : Finset (Cube.Vertex 4)) (P : MvPolynomial (Cube.Vertex 4) K) : Prop :=
  ∃ (D : CosetDecomp H) (c : (Fin 4 → Fin 2) → K), P = bracketPoly D c

/-- Plücker identity: any perfect matching of four vertices `{q 0, q 1, q 2, q 3}` lies in the
`K`-span of `cosetBasis q 0` and `cosetBasis q 1`. -/
theorem cosetBasis_perm_mem_span (q : Fin 4 → Cube.Vertex 4) (σ : Equiv.Perm (Fin 4)) (b : Fin 2) :
    ∃ α β : K, cosetBasis (q ∘ σ) b = C α * cosetBasis q 0 + C β * cosetBasis q 1 := by
  have hmatch : ∀ (i j k l : Fin 4), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∃ α β : K, (X (q i) - X (q j)) * (X (q k) - X (q l)) =
        C α * cosetBasis q 0 + C β * cosetBasis q 1 := by
    intro i j k l hij hik hil hjk hjl hkl
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      (dsimp only at *;
       simp only [h0, h1, h2, h3] at *;
       first
       | contradiction
       | (refine ⟨1, 0, ?_⟩; simp only [cosetBasis, map_one, map_zero, one_mul, zero_mul, add_zero] <;> ring1)
       | (refine ⟨-1, 0, ?_⟩; simp only [cosetBasis, map_neg, map_one, map_zero, zero_mul, add_zero] <;> ring1)
       | (refine ⟨0, 1, ?_⟩; simp only [cosetBasis, map_one, map_zero, one_mul, zero_mul, zero_add] <;> ring1)
       | (refine ⟨0, -1, ?_⟩; simp only [cosetBasis, map_neg, map_one, map_zero, zero_mul, zero_add] <;> ring1)
       | (refine ⟨-1, 1, ?_⟩; simp only [cosetBasis, map_neg, map_one, one_mul] <;> ring1)
       | (refine ⟨1, -1, ?_⟩; simp only [cosetBasis, map_neg, map_one, one_mul] <;> ring1))
  fin_cases b
  · exact hmatch (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  · exact hmatch (σ 0) (σ 2) (σ 1) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

/-- A product of 4 linear combinations of `cosetBasis` expands into a `bracketPoly`. -/
private theorem prod_linear_comb_eq_bracketPoly {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (a : Fin 4 → Fin 2 → K) :
    ∏ r : Fin 4, (C (a r 0) * cosetBasis (D.vtx r) 0 + C (a r 1) * cosetBasis (D.vtx r) 1) =
      bracketPoly D (fun e ↦ ∏ r : Fin 4, a r (e r)) := by
  have h1 : ∀ r : Fin 4,
      C (a r 0) * cosetBasis (D.vtx r) 0 + C (a r 1) * cosetBasis (D.vtx r) 1 =
      ∑ b : Fin 2, C (a r b) * cosetBasis (D.vtx r) b := fun r ↦ by
    rw [Fin.sum_univ_two]
  simp_rw [h1, Fintype.prod_sum]
  unfold bracketPoly bracketProd
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_mul_distrib, map_prod]

/-- Linear combinations of `bracketPoly` stay in `bracketPoly`. -/
private theorem sum_C_mul_bracketPoly {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    {ι : Type*} [Fintype ι] (w : ι → K) (c : ι → (Fin 4 → Fin 2) → K) :
    ∑ i : ι, C (w i) * bracketPoly D (c i) =
      bracketPoly D (fun e ↦ ∑ i : ι, w i * c i e) := by
  unfold bracketPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, mul_assoc]

/-- **Basis independence**: for any `CosetDecomp H` `D`, `MemBracketSpan H P` iff `P` is a
`bracketPoly D c` in the basis of `D`. -/
theorem memBracketSpan_iff_of_decomp {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    (D : CosetDecomp H) (P : MvPolynomial (Cube.Vertex 4) K) :
    MemBracketSpan H P ↔ ∃ c : (Fin 4 → Fin 2) → K, P = bracketPoly D c := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨D, c, hc⟩⟩
  rintro ⟨D', c', rfl⟩
  let π : Fin 4 → Fin 4 := fun r ↦ D.cosetOf (D'.vtx r 0)
  have hπ_row : ∀ r s, D.cosetOf (D'.vtx r s) = π r := fun r s ↦ by
    have hmem : vxor (D'.vtx r s) (D'.vtx r 0) ∈ H := D'.same_coset r s 0
    exact (D.vxor_mem_iff hH _ _).mp hmem
  have hπ_inj : Function.Injective π := fun r₁ r₂ hr ↦ by
    have hmem : vxor (D'.vtx r₁ 0) (D'.vtx r₂ 0) ∈ H := (D.vxor_mem_iff hH _ _).mpr hr
    have := (D'.vxor_mem_iff hH _ _).mp hmem
    simpa [D'.cosetOf_vtx] using this
  let πe : Equiv.Perm (Fin 4) := Equiv.ofBijective π ⟨hπ_inj, Finite.injective_iff_surjective.mp hπ_inj⟩
  have hσ_inj : ∀ r, Function.Injective (fun s ↦ D.posOf (D'.vtx r s)) := fun r s₁ s₂ hs ↦ by
    have hs' : D.posOf (D'.vtx r s₁) = D.posOf (D'.vtx r s₂) := hs
    have hv : D'.vtx r s₁ = D'.vtx r s₂ := by
      rw [← D.vtx_cosetOf_posOf (D'.vtx r s₁), ← D.vtx_cosetOf_posOf (D'.vtx r s₂),
        hπ_row r s₁, hπ_row r s₂, hs']
    exact (D'.vtx_inj hv).2
  let σ : Fin 4 → Equiv.Perm (Fin 4) := fun r ↦
    Equiv.ofBijective (fun s ↦ D.posOf (D'.vtx r s))
      ⟨hσ_inj r, Finite.injective_iff_surjective.mp (hσ_inj r)⟩
  have hrow_eq : ∀ r, D'.vtx r = D.vtx (πe r) ∘ σ r := fun r ↦ by
    funext s
    change D'.vtx r s = D.vtx (π r) (D.posOf (D'.vtx r s))
    rw [← hπ_row r s, D.vtx_cosetOf_posOf]
  have hprod : ∀ e' : Fin 4 → Fin 2, ∃ ce : (Fin 4 → Fin 2) → K,
      bracketProd D' e' = bracketPoly D ce := by
    intro e'
    have hcoeff : ∀ r : Fin 4, ∃ a : Fin 2 → K,
        cosetBasis (D'.vtx r) (e' r) =
          C (a 0) * cosetBasis (D.vtx (πe r)) 0 + C (a 1) * cosetBasis (D.vtx (πe r)) 1 := by
      intro r
      rw [hrow_eq r]
      obtain ⟨α, β, hab⟩ := cosetBasis_perm_mem_span (K := K) (D.vtx (πe r)) (σ r) (e' r)
      exact ⟨![α, β], hab⟩
    choose a ha using hcoeff
    refine ⟨fun e ↦ ∏ r : Fin 4, a (πe.symm r) (e r), ?_⟩
    unfold bracketProd
    simp_rw [ha]
    rw [← Equiv.prod_comp πe.symm]
    simp only [Equiv.apply_symm_apply]
    exact prod_linear_comb_eq_bracketPoly D (fun r b ↦ a (πe.symm r) b)
  choose ce hce using hprod
  refine ⟨fun e ↦ ∑ e' : Fin 4 → Fin 2, c' e' * ce e' e, ?_⟩
  unfold bracketPoly
  simp_rw [hce]
  exact sum_C_mul_bracketPoly D c' ce

/-! ## Evaluation and multiaffinity -/

/-- Evaluation of `cosetBasis q b` at `f`. -/
theorem eval_cosetBasis (q : Fin 4 → Cube.Vertex 4) (b : Fin 2) (f : Cube.Vertex 4 → K) :
    MvPolynomial.eval f (cosetBasis q b) = match b with
      | 0 => (f (q 0) - f (q 1)) * (f (q 2) - f (q 3))
      | 1 => (f (q 0) - f (q 2)) * (f (q 1) - f (q 3)) := by
  fin_cases b <;> simp [cosetBasis]

/-- Variables of `cosetBasis q b` lie in `{q 0, q 1, q 2, q 3}`. -/
theorem vars_cosetBasis_subset (q : Fin 4 → Cube.Vertex 4) (b : Fin 2) :
    (cosetBasis (K := K) q b).vars ⊆ Finset.univ.image q := by
  intro v hv
  fin_cases b <;>
  · simp only [cosetBasis] at hv
    rcases Finset.mem_union.mp (vars_mul _ _ hv) with h | h <;>
    · rw [sub_eq_add_neg] at h
      rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h' <;>
      · have heq : v = _ := Finset.mem_singleton.mp (by simpa using h')
        subst heq
        exact Finset.mem_image_of_mem q (Finset.mem_univ _)

theorem degreeOf_cosetBasis_of_notMem {q : Fin 4 → Cube.Vertex 4} {v : Cube.Vertex 4}
    (hv : ∀ s, q s ≠ v) (b : Fin 2) : (cosetBasis (K := K) q b).degreeOf v = 0 := by
  by_contra h
  have hmem := mem_vars_iff_degreeOf_ne_zero.mpr h
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_cosetBasis_subset q b hmem)
  exact hv s hs

theorem degreeOf_cosetBasis_le_one {q : Fin 4 → Cube.Vertex 4} (hq : Function.Injective q)
    (b : Fin 2) (v : Cube.Vertex 4) : (cosetBasis (K := K) q b).degreeOf v ≤ 1 := by
  have hsub (x y : Cube.Vertex 4) (w : Cube.Vertex 4) :
      (X x - X y : MvPolynomial (Cube.Vertex 4) K).degreeOf w ≤
        if w = x ∨ w = y then 1 else 0 := by
    refine (degreeOf_sub_le w (X x) (X y)).trans ?_
    simp only [degreeOf_X]
    by_cases hwx : x = w <;> by_cases hwy : y = w <;> simp [hwx, hwy, eq_comm]
  fin_cases b
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hsub (q 0) (q 1) v
    have h2 := hsub (q 2) (q 3) v
    have hne02 : q 0 ≠ q 2 := hq.ne (by decide)
    have hne03 : q 0 ≠ q 3 := hq.ne (by decide)
    have hne12 : q 1 ≠ q 2 := hq.ne (by decide)
    have hne13 : q 1 ≠ q 3 := hq.ne (by decide)
    by_cases ha : v = q 0 ∨ v = q 1 <;> by_cases hb : v = q 2 ∨ v = q 3
    · exfalso; rcases ha with rfl | rfl <;> rcases hb with h | h <;>
        first | exact hne02 h | exact hne03 h | exact hne12 h | exact hne13 h
    · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
    · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
    · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hsub (q 0) (q 2) v
    have h2 := hsub (q 1) (q 3) v
    have hne01 : q 0 ≠ q 1 := hq.ne (by decide)
    have hne03 : q 0 ≠ q 3 := hq.ne (by decide)
    have hne21 : q 2 ≠ q 1 := hq.ne (by decide)
    have hne23 : q 2 ≠ q 3 := hq.ne (by decide)
    by_cases ha : v = q 0 ∨ v = q 2 <;> by_cases hb : v = q 1 ∨ v = q 3
    · exfalso; rcases ha with rfl | rfl <;> rcases hb with h | h <;>
        first | exact hne01 h | exact hne03 h | exact hne21 h | exact hne23 h
    · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
    · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
    · simp only [ha, hb, ↓reduceIte] at h1 h2; omega

/-- Every polynomial in the 16D bracket span is multiaffine (`degreeOf v ≤ 1` for all `v`). -/
theorem degreeOf_le_one_of_memBracketSpan {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (v : Cube.Vertex 4) :
    P.degreeOf v ≤ 1 := by
  obtain ⟨D, c, rfl⟩ := hP
  unfold bracketPoly
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun e _ ↦ ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  unfold bracketProd
  refine (degreeOf_prod_le v _ _).trans ?_
  set r₀ := D.cosetOf v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have hother : ∑ r ∈ Finset.univ.erase r₀, (cosetBasis (K := K) (D.vtx r) (e r)).degreeOf v = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    refine degreeOf_cosetBasis_of_notMem (fun s hs ↦ ?_) _
    have := D.cosetOf_vtx r s
    rw [hs] at this
    exact Finset.ne_of_mem_erase hr this.symm
  rw [hother, add_zero]
  exact degreeOf_cosetBasis_le_one (fun s₁ s₂ h ↦ (D.vtx_inj h).2) (e r₀) v

/-- Every polynomial in the 16D bracket span defines a multiaffine 16-vertex function. -/
theorem multiAffine4_of_memBracketSpan {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) :
    MultiAffine4 (polyFn P) :=
  multiAffine4_polyFn (degreeOf_le_one_of_memBracketSpan hP)

/-! ## Coset-wise translation invariance -/

/-- Shifting `f` by any function `δ` constant on cosets of `H` preserves `polyFn P`. -/
theorem polyFn_add_cosetShift {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    (f δ : Cube.Vertex 4 → K) (hδ : ∀ u v, vxor u v ∈ H → δ u = δ v) :
    polyFn P (fun v ↦ f v + δ v) = polyFn P f := by
  obtain ⟨D, c, rfl⟩ := hP
  simp only [polyFn, bracketPoly, bracketProd, map_sum, map_mul, eval_C, map_prod]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have h01 : δ (D.vtx r 0) = δ (D.vtx r 1) := hδ _ _ (D.same_coset r 0 1)
  have h02 : δ (D.vtx r 0) = δ (D.vtx r 2) := hδ _ _ (D.same_coset r 0 2)
  have h03 : δ (D.vtx r 0) = δ (D.vtx r 3) := hδ _ _ (D.same_coset r 0 3)
  rw [eval_cosetBasis, eval_cosetBasis]
  generalize e r = b
  fin_cases b
  · change (f (D.vtx r 0) + δ (D.vtx r 0) - (f (D.vtx r 1) + δ (D.vtx r 1))) *
        (f (D.vtx r 2) + δ (D.vtx r 2) - (f (D.vtx r 3) + δ (D.vtx r 3))) =
        (f (D.vtx r 0) - f (D.vtx r 1)) * (f (D.vtx r 2) - f (D.vtx r 3))
    rw [← h01, ← h02, ← h03]; ring
  · change (f (D.vtx r 0) + δ (D.vtx r 0) - (f (D.vtx r 2) + δ (D.vtx r 2))) *
        (f (D.vtx r 1) + δ (D.vtx r 1) - (f (D.vtx r 3) + δ (D.vtx r 3))) =
        (f (D.vtx r 0) - f (D.vtx r 2)) * (f (D.vtx r 1) - f (D.vtx r 3))
    rw [← h01, ← h02, ← h03]; ring

/-- Shifting `f` by a coset-constant function `δ` preserves `slope4 (polyFn P)`. -/
theorem slope4_add_cosetShift {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    (f δ : Cube.Vertex 4 → K) (hδ : ∀ u v, vxor u v ∈ H → δ u = δ v) :
    slope4 (polyFn P) (fun v ↦ f v + δ v) = slope4 (polyFn P) f := by
  have hQ := multiAffine4_of_memBracketSpan hP
  have hupd (t : K) :
      update (fun v ↦ f v + δ v) top4V (t + δ top4V) = fun v ↦ update f top4V t v + δ v := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have h1 := polyFn_add_cosetShift hP (update f top4V 1) δ hδ
  have h0 := polyFn_add_cosetShift hP (update f top4V 0) δ hδ
  rw [← hupd 1] at h1
  rw [← hupd 0] at h0
  have hlin (t : K) :
      polyFn P (update (fun v ↦ f v + δ v) top4V t) =
        polyFn P (update (fun v ↦ f v + δ v) top4V 0) + t * slope4 (polyFn P) (fun v ↦ f v + δ v) := by
    have := hQ (fun v ↦ f v + δ v) top4V t
    unfold slope4
    linear_combination this
  have h1' := hlin (1 + δ top4V)
  have h0' := hlin (0 + δ top4V)
  rw [h1] at h1'
  rw [h0] at h0'
  unfold slope4 at h1' h0' ⊢
  linear_combination h0' - h1'

/-- Shifting `f` by a coset-constant function `δ` preserves `solveDet4 (polyFn P) u`. -/
theorem solveDet4_add_cosetShift {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    (u : Cube.Vertex 4) (f δ : Cube.Vertex 4 → K) (hδ : ∀ x y, vxor x y ∈ H → δ x = δ y) :
    solveDet4 (polyFn P) u (fun v ↦ f v + δ v) = solveDet4 (polyFn P) u f := by
  by_cases hu : u = top4V
  · subst hu; simp [solveDet4, update_idem]
  have hQ := multiAffine4_of_memBracketSpan hP
  have hshift (t z : K) :
      polyFn P (update (update (fun v ↦ f v + δ v) top4V (t + δ top4V)) u (z + δ u)) =
        polyFn P (update (update f top4V t) u z) := by
    have heq : update (update (fun v ↦ f v + δ v) top4V (t + δ top4V)) u (z + δ u) =
        fun v ↦ update (update f top4V t) u z v + δ v := by
      funext v
      by_cases hvu : v = u
      · subst hvu; simp
      · by_cases hvt : v = top4V
        · subst hvt; simp [hvu]
        · simp [hvu, hvt]
    rw [heq]
    exact polyFn_add_cosetShift hP _ δ hδ
  set f' := fun v ↦ f v + δ v
  set a := polyFn P (update (update f' top4V 0) u 0)
  set b := polyFn P (update (update f' top4V 1) u 0)
  set c := polyFn P (update (update f' top4V 0) u 1)
  set d := polyFn P (update (update f' top4V 1) u 1)
  have hbilin (t z : K) :
      polyFn P (update (update f' top4V t) u z) =
        a + t * (b - a) + z * (c - a) + t * z * (d - b - c + a) := by
    have hz := hQ (update f' top4V t) u z
    have ht (z' : K) := hQ (update f' u z') top4V t
    simp only [update_comm hu] at hz ht
    rw [hz, ht 0, ht 1]
    ring
  have h00 := (hshift 0 0).symm.trans (hbilin _ _)
  have h10 := (hshift 1 0).symm.trans (hbilin _ _)
  have h01 := (hshift 0 1).symm.trans (hbilin _ _)
  have h11 := (hshift 1 1).symm.trans (hbilin _ _)
  change a * d - b * c = _
  unfold solveDet4
  rw [h00, h10, h01, h11]
  ring

/-- **Invisibility of different-coset equalities**: if `a` and `b` lie in different cosets of `H`,
any configuration `f` can be coset-shifted to `f'` with `f' a = f' b`, preserving `polyFn P`,
`slope4 (polyFn P)`, and `solveDet4 (polyFn P) u`. -/
theorem exists_eq_of_not_sameCoset {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    {a b : Cube.Vertex 4} (hab : vxor a b ∉ H) (f : Cube.Vertex 4 → K) :
    ∃ f' : Cube.Vertex 4 → K, f' a = f' b ∧
      polyFn P f' = polyFn P f ∧
      slope4 (polyFn P) f' = slope4 (polyFn P) f ∧
      ∀ u, solveDet4 (polyFn P) u f' = solveDet4 (polyFn P) u f := by
  classical
  let δ : Cube.Vertex 4 → K := fun v ↦ if vxor a v ∈ H then f b - f a else 0
  have hδ : ∀ x y, vxor x y ∈ H → δ x = δ y := fun x y hxy ↦ by
    have hiff : vxor a x ∈ H ↔ vxor a y ∈ H := by
      constructor
      · intro hax
        have : vxor (vxor a x) (vxor x y) = vxor a y := by
          rw [vxor_assoc, vxor_cancel_left]
        rw [← this]; exact hH.2.1 _ hax _ hxy
      · intro hay
        have : vxor (vxor a y) (vxor x y) = vxor a x := by
          rw [vxor_comm x y, vxor_assoc, vxor_cancel_left]
        rw [← this]; exact hH.2.1 _ hay _ hxy
    simp [δ, hiff]
  refine ⟨fun v ↦ f v + δ v, ?_, polyFn_add_cosetShift hP f δ hδ,
    slope4_add_cosetShift hP f δ hδ, fun u ↦ solveDet4_add_cosetShift hP u f δ hδ⟩
  simp [δ, vxor_self, hH.1, hab]

/-! ## Decomposition along one coset, full support, and irreducibility consequences -/

/-- Expand `bracketPoly D c` along coset `r₀`: `P = B₀^(r₀) * Q₀ + B₁^(r₀) * Q₁`,
where `Q₀, Q₁` do not involve any vertex of coset `r₀`. -/
noncomputable def sliceCoeff {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (c : (Fin 4 → Fin 2) → K) (r₀ : Fin 4) (b : Fin 2) : MvPolynomial (Cube.Vertex 4) K :=
  ∑ e : {e : Fin 4 → Fin 2 // e r₀ = b},
    C (c e.val) * ∏ r ∈ Finset.univ.erase r₀, cosetBasis (D.vtx r) (e.val r)

theorem vars_sliceCoeff_disjoint {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (c : (Fin 4 → Fin 2) → K) (r₀ : Fin 4) (b : Fin 2) (s : Fin 4) :
    D.vtx r₀ s ∉ (sliceCoeff D c r₀ b).vars := by
  intro hv
  unfold sliceCoeff at hv
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
  rcases Finset.mem_union.mp (vars_mul _ _ he) with hc | hp
  · simp at hc
  · obtain ⟨r, hr, hrv⟩ := Finset.mem_biUnion.mp (vars_prod _ hp)
    obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp (vars_cosetBasis_subset (D.vtx r) (e.val r) hrv)
    exact Finset.ne_of_mem_erase hr (D.vtx_inj hs').1

theorem bracketPoly_eq_slice {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (c : (Fin 4 → Fin 2) → K) (r₀ : Fin 4) :
    bracketPoly D c =
      cosetBasis (D.vtx r₀) 0 * sliceCoeff D c r₀ 0 +
      cosetBasis (D.vtx r₀) 1 * sliceCoeff D c r₀ 1 := by
  unfold bracketPoly sliceCoeff
  have hsplit : ∀ f : (Fin 4 → Fin 2) → MvPolynomial (Cube.Vertex 4) K,
      ∑ e : Fin 4 → Fin 2, f e =
        (∑ e : {e : Fin 4 → Fin 2 // e r₀ = 0}, f e.val) +
        (∑ e : {e : Fin 4 → Fin 2 // e r₀ = 1}, f e.val) := by
    intro f
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin 4 → Fin 2 ↦ e r₀ = 0)]
    congr 1
    · rw [← Finset.sum_subtype (Finset.univ.filter fun e : Fin 4 → Fin 2 ↦ e r₀ = 0)
        (fun e ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f]
    · have h1 : Finset.univ.filter (fun e : Fin 4 → Fin 2 ↦ ¬ e r₀ = 0) =
          Finset.univ.filter (fun e : Fin 4 → Fin 2 ↦ e r₀ = 1) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize e r₀ = z; fin_cases z <;> decide
      rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun e : Fin 4 → Fin 2 ↦ e r₀ = 1)
        (fun e ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f]
  rw [hsplit, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;>
  · unfold bracketProd
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀), e.2]
    ring

/-- Every `sliceCoeff` is multiaffine (degree at most 1 in every variable). -/
theorem degreeOf_sliceCoeff_le_one {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (c : (Fin 4 → Fin 2) → K) (r₀ : Fin 4) (b : Fin 2) (v : Cube.Vertex 4) :
    (sliceCoeff D c r₀ b).degreeOf v ≤ 1 := by
  unfold sliceCoeff
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun e _ ↦ ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v _ _).trans ?_
  by_cases hv : D.cosetOf v = r₀
  · have hzero : ∀ r ∈ Finset.univ.erase r₀, (cosetBasis (K := K) (D.vtx r) (e.1 r)).degreeOf v = 0 := by
      intro r hr
      refine degreeOf_cosetBasis_of_notMem (fun s hs ↦ ?_) _
      exact Finset.ne_of_mem_erase hr (by rw [← hv, ← hs, D.cosetOf_vtx])
    rw [Finset.sum_eq_zero hzero]; omega
  · have hmem : D.cosetOf v ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (D.cosetOf v)]
    · exact degreeOf_cosetBasis_le_one (fun s₁ s₂ h ↦ (D.vtx_inj h).2) _ v
    · intro r _ hne
      refine degreeOf_cosetBasis_of_notMem (fun s hs ↦ ?_) _
      exact hne (by rw [← hs, D.cosetOf_vtx])
    · intro h; exact absurd hmem h

/-- Linear independence of `cosetBasis (D.vtx r₀) 0` and `cosetBasis (D.vtx r₀) 1` over
polynomials free of coset `r₀`. -/
theorem slice_eq_zero_of_eq {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    {r₀ : Fin 4} {Q₀ Q₁ : MvPolynomial (Cube.Vertex 4) K}
    (hQ₀ : ∀ s, D.vtx r₀ s ∉ Q₀.vars) (hQ₁ : ∀ s, D.vtx r₀ s ∉ Q₁.vars)
    (h : cosetBasis (D.vtx r₀) 0 * Q₀ + cosetBasis (D.vtx r₀) 1 * Q₁ = 0) :
    Q₀ = 0 ∧ Q₁ = 0 := by
  let sub (a₀ a₁ a₂ a₃ : K) : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K :=
    update (update (update (update X (D.vtx r₀ 0) (C a₀)) (D.vtx r₀ 1) (C a₁))
      (D.vtx r₀ 2) (C a₂)) (D.vtx r₀ 3) (C a₃)
  have hsub_free (a₀ a₁ a₂ a₃ : K) (G : MvPolynomial (Cube.Vertex 4) K)
      (hG : ∀ s, D.vtx r₀ s ∉ G.vars) : aeval (sub a₀ a₁ a₂ a₃) G = G := by
    trans aeval (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) G
    · refine aeval_eq_of_eq_on_vars (R := K) (S := MvPolynomial (Cube.Vertex 4) K) fun v hv ↦ ?_
      have h0 : v ≠ D.vtx r₀ 0 := fun heq ↦ hG 0 (heq ▸ hv)
      have h1 : v ≠ D.vtx r₀ 1 := fun heq ↦ hG 1 (heq ▸ hv)
      have h2 : v ≠ D.vtx r₀ 2 := fun heq ↦ hG 2 (heq ▸ hv)
      have h3 : v ≠ D.vtx r₀ 3 := fun heq ↦ hG 3 (heq ▸ hv)
      simp [sub, h0, h1, h2, h3]
    · simp
  have hsub_vtx (a₀ a₁ a₂ a₃ : K) :
      sub a₀ a₁ a₂ a₃ (D.vtx r₀ 0) = C a₀ ∧
      sub a₀ a₁ a₂ a₃ (D.vtx r₀ 1) = C a₁ ∧
      sub a₀ a₁ a₂ a₃ (D.vtx r₀ 2) = C a₂ ∧
      sub a₀ a₁ a₂ a₃ (D.vtx r₀ 3) = C a₃ := by
    have hne : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ → D.vtx r₀ s₁ ≠ D.vtx r₀ s₂ := fun s₁ s₂ hs heq ↦
      hs (D.vtx_inj heq).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [sub, hne 0 3 (by decide), hne 0 2 (by decide), hne 0 1 (by decide)]
    · simp [sub, hne 1 3 (by decide), hne 1 2 (by decide)]
    · simp [sub, hne 2 3 (by decide)]
    · simp [sub]
  constructor
  · have := congrArg (aeval (sub 1 0 1 0)) h
    obtain ⟨e0, e1, e2, e3⟩ := hsub_vtx 1 0 1 0
    simp only [map_add, map_mul, map_zero, cosetBasis, map_sub, aeval_X, e0, e1, e2, e3,
      hsub_free _ _ _ _ Q₀ hQ₀, hsub_free _ _ _ _ Q₁ hQ₁] at this
    simpa using this
  · have := congrArg (aeval (sub 1 1 0 0)) h
    obtain ⟨e0, e1, e2, e3⟩ := hsub_vtx 1 1 0 0
    simp only [map_add, map_mul, map_zero, cosetBasis, map_sub, aeval_X, e0, e1, e2, e3,
      hsub_free _ _ _ _ Q₀ hQ₀, hsub_free _ _ _ _ Q₁ hQ₁] at this
    simpa using this

/-- **Full support**: every nonzero polynomial in the 16D bracket span depends on all 16 vertices. -/
theorem mem_vars_of_memBracketSpan_ne_zero {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (hP0 : P ≠ 0)
    (v : Cube.Vertex 4) : v ∈ P.vars := by
  obtain ⟨D, c, rfl⟩ := hP
  set r₀ := D.cosetOf v
  set s₀ := D.posOf v
  have hv : D.vtx r₀ s₀ = v := D.vtx_cosetOf_posOf v
  rw [← hv]
  by_contra hnot
  have hsub_eq (a : K) : aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
      (D.vtx r₀ s₀) (C a)) (bracketPoly D c) = bracketPoly D c := by
    trans aeval (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) (bracketPoly D c)
    · refine aeval_eq_of_eq_on_vars (R := K) (S := MvPolynomial (Cube.Vertex 4) K) fun w hw ↦ ?_
      have hne : w ≠ D.vtx r₀ s₀ := fun h ↦ hnot (h ▸ hw)
      simp [hne]
    · simp
  set Q₀ := sliceCoeff D c r₀ 0
  set Q₁ := sliceCoeff D c r₀ 1
  have hPeq : bracketPoly D c = cosetBasis (D.vtx r₀) 0 * Q₀ + cosetBasis (D.vtx r₀) 1 * Q₁ :=
    bracketPoly_eq_slice D c r₀
  have hQ₀ : ∀ s, D.vtx r₀ s ∉ Q₀.vars := vars_sliceCoeff_disjoint D c r₀ 0
  have hQ₁ : ∀ s, D.vtx r₀ s ∉ Q₁.vars := vars_sliceCoeff_disjoint D c r₀ 1
  let sub (a : Fin 4 → K) : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K :=
    update (update (update (update X (D.vtx r₀ 0) (C (a 0))) (D.vtx r₀ 1) (C (a 1)))
      (D.vtx r₀ 2) (C (a 2))) (D.vtx r₀ 3) (C (a 3))
  have hsub_free (a : Fin 4 → K) (G : MvPolynomial (Cube.Vertex 4) K)
      (hG : ∀ s, D.vtx r₀ s ∉ G.vars) : aeval (sub a) G = G := by
    trans aeval (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) G
    · refine aeval_eq_of_eq_on_vars (R := K) (S := MvPolynomial (Cube.Vertex 4) K) fun w hw ↦ ?_
      have hne (s : Fin 4) : w ≠ D.vtx r₀ s := fun h ↦ hG s (h ▸ hw)
      simp [sub, hne 0, hne 1, hne 2, hne 3]
    · simp
  have hsub_vtx (a : Fin 4 → K) (s : Fin 4) : sub a (D.vtx r₀ s) = C (a s) := by
    have hne : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ → D.vtx r₀ s₁ ≠ D.vtx r₀ s₂ := fun s₁ s₂ hs heq ↦
      hs (D.vtx_inj heq).2
    fin_cases s
    · simp [sub, hne 0 3 (by decide), hne 0 2 (by decide), hne 0 1 (by decide)]
    · simp [sub, hne 1 3 (by decide), hne 1 2 (by decide)]
    · simp [sub, hne 2 3 (by decide)]
    · simp [sub]
  have hdiff (a : Fin 4 → K) :
      aeval (sub (update a s₀ 1)) (bracketPoly D c) =
        aeval (sub (update a s₀ 0)) (bracketPoly D c) := by
    have hcomp (t : K) : aeval (sub (update a s₀ t)) (bracketPoly D c) =
        aeval (sub a) (aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
          (D.vtx r₀ s₀) (C t)) (bracketPoly D c)) := by
      rw [aeval_comp_aeval]
      congr 2
      funext w
      by_cases hw : w = D.vtx r₀ s₀
      · subst hw; simp [hsub_vtx]
      · simp only [update_of_ne hw, aeval_X]
        by_cases hmem : ∃ s, D.vtx r₀ s = w
        · obtain ⟨s, rfl⟩ := hmem
          have hs : s ≠ s₀ := fun h ↦ hw (by rw [h])
          rw [hsub_vtx, hsub_vtx, update_of_ne hs]
        · push Not at hmem
          simp [sub, (hmem 0).symm, (hmem 1).symm, (hmem 2).symm, (hmem 3).symm]
    rw [hcomp 1, hcomp 0, hsub_eq 1, hsub_eq 0]
  have heval_sub (a : Fin 4 → K) :
      aeval (sub a) (bracketPoly D c) =
        C ((a 0 - a 1) * (a 2 - a 3)) * Q₀ + C ((a 0 - a 2) * (a 1 - a 3)) * Q₁ := by
    rw [hPeq, map_add, map_mul, map_mul, hsub_free a Q₀ hQ₀, hsub_free a Q₁ hQ₁]
    unfold cosetBasis
    simp only [map_mul, map_sub, aeval_X, hsub_vtx]
  have hQ0_zero : Q₀ = 0 := by
    have h0 : ∀ s : Fin 4,
        (∀ a : Fin 4 → K,
          C ((update a s 1 0 - update a s 1 1) * (update a s 1 2 - update a s 1 3)) * Q₀ +
          C ((update a s 1 0 - update a s 1 2) * (update a s 1 1 - update a s 1 3)) * Q₁ =
          C ((update a s 0 0 - update a s 0 1) * (update a s 0 2 - update a s 0 3)) * Q₀ +
          C ((update a s 0 0 - update a s 0 2) * (update a s 0 1 - update a s 0 3)) * Q₁) →
        Q₀ = 0 := by
      intro s hs
      fin_cases s
      · have h := hs ![0, 0, 1, 0]; simpa using h
      · have h := hs ![1, 0, 1, 0]; simpa using h.symm
      · have h := hs ![1, 0, 0, 0]; simpa using h
      · have h := hs ![1, 0, 1, 0]; simpa using h.symm
    exact h0 s₀ fun a ↦ by have h := hdiff a; rwa [heval_sub, heval_sub] at h
  have hQ1_zero : Q₁ = 0 := by
    have h1 : ∀ s : Fin 4,
        (∀ a : Fin 4 → K,
          C ((update a s 1 0 - update a s 1 1) * (update a s 1 2 - update a s 1 3)) * Q₀ +
          C ((update a s 1 0 - update a s 1 2) * (update a s 1 1 - update a s 1 3)) * Q₁ =
          C ((update a s 0 0 - update a s 0 1) * (update a s 0 2 - update a s 0 3)) * Q₀ +
          C ((update a s 0 0 - update a s 0 2) * (update a s 0 1 - update a s 0 3)) * Q₁) →
        Q₁ = 0 := by
      intro s hs
      fin_cases s
      · have h := hs ![0, 1, 0, 0]; simpa using h
      · have h := hs ![1, 0, 0, 0]; simpa using h
      · have h := hs ![1, 1, 0, 0]; simpa using h.symm
      · have h := hs ![1, 1, 0, 0]; simpa using h.symm
    exact h1 s₀ fun a ↦ by have h := hdiff a; rwa [heval_sub, heval_sub] at h
  apply hP0
  rw [hPeq, hQ0_zero, hQ1_zero, mul_zero, mul_zero, add_zero]

/-- A nonconstant polynomial with `v ∈ vars` is not a unit. -/
theorem not_isUnit_of_mem_vars {σ : Type*} {G : MvPolynomial σ K} {v : σ} (hv : v ∈ G.vars) :
    ¬ IsUnit G := by
  intro hu
  rw [isUnit_iff_eq_C_of_isReduced] at hu
  obtain ⟨c, -, rfl⟩ := hu
  simp at hv

/-- No linear difference `X a - X b` (`a ≠ b`) divides an irreducible polynomial in the 16D span. -/
theorem not_dvd_sub_of_irreducible {H : Finset (Cube.Vertex 4)}
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (hirr : Irreducible P)
    {a b : Cube.Vertex 4} (hab : a ≠ b) : ¬ (X a - X b ∣ P) := by
  rintro ⟨R, hR⟩
  have h1 : ¬ IsUnit (X a - X b : MvPolynomial (Cube.Vertex 4) K) := by
    apply not_isUnit_of_mem_vars (v := a)
    rw [mem_vars_iff_degreeOf_ne_zero]
    have ha : (X a : MvPolynomial (Cube.Vertex 4) K).degreeOf a = 1 := by simp
    have hb : (X b : MvPolynomial (Cube.Vertex 4) K).degreeOf a = 0 := by simp [degreeOf_X, hab]
    intro h0
    have hle := degreeOf_add_le a (X a - X b : MvPolynomial (Cube.Vertex 4) K) (X b)
    rw [sub_add_cancel, ha, h0, hb] at hle
    omega
  rcases hirr.isUnit_or_isUnit hR with hu | hu
  · exact h1 hu
  · rw [isUnit_iff_eq_C_of_isReduced] at hu
    obtain ⟨c, -, rfl⟩ := hu
    have hthird : ∃ w : Cube.Vertex 4, w ≠ a ∧ w ≠ b := by
      have hlt : ({a, b} : Finset (Cube.Vertex 4)).card < (Finset.univ : Finset (Cube.Vertex 4)).card := by
        calc ({a, b} : Finset (Cube.Vertex 4)).card ≤ 2 := Finset.card_le_two
          _ < 16 := by norm_num
          _ = (Finset.univ : Finset (Cube.Vertex 4)).card := by decide
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨w, by simpa using hw⟩
    obtain ⟨w, hwa, hwb⟩ := hthird
    have hwP := mem_vars_of_memBracketSpan_ne_zero hP hirr.ne_zero w
    rw [hR] at hwP
    rcases Finset.mem_union.mp (vars_mul _ _ hwP) with h | h
    · rw [sub_eq_add_neg] at h
      rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
      · exact hwa (Finset.mem_singleton.mp (by simpa using h'))
      · exact hwb (Finset.mem_singleton.mp (by simpa using h'))
    · simp at h

/-- If a polynomial vanishes whenever `f a = f b` (over an infinite field), then `X a - X b ∣ P`. -/
theorem dvd_sub_of_eval_eq_zero_on_eq [Infinite K] {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {a b : σ} (hab : a ≠ b)
    (h : ∀ f : σ → K, MvPolynomial.eval f P = 0 ∨ f a ≠ f b) : X a - X b ∣ P := by
  set P₀ := aeval (update (X : σ → MvPolynomial σ K) a (X b)) P with hP₀_def
  have hP₀ : P₀ = 0 := by
    apply CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero (α := MvPolynomial σ K))
    intro f _
    have hev : MvPolynomial.eval f P₀ = MvPolynomial.eval (update f a (f b)) P := by
      rw [hP₀_def, eval_aeval_eq]
      congr 2; funext v
      by_cases hv : v = a
      · subst hv; simp
      · simp [hv]
    rw [hev]
    exact (h (update f a (f b))).resolve_right (not_not.mpr (by simp [hab.symm]))
  have hdvd : ∀ G : MvPolynomial σ K,
      X a - X b ∣ G - aeval (update (X : σ → MvPolynomial σ K) a (X b)) G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, show p + q - (aeval _ p + aeval _ q) = (p - aeval _ p) + (q - aeval _ q) by ring]
      exact dvd_add hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      by_cases hv : v = a
      · rw [hv, update_self]
        have heq : p * X a - aeval (update X a (X b)) p * X b =
            (p - aeval (update X a (X b)) p) * X a + aeval (update X a (X b)) p * (X a - X b) := by
          ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_left _ _)
      · rw [update_of_ne hv, ← sub_mul]
        exact dvd_mul_of_dvd_left hp _
  have := hdvd P
  rw [← hP₀_def, hP₀, sub_zero] at this
  exact this

/-- **Nonvanishing of `slope4` on any single equality hyperplane**: for an irreducible `P` in the
16D span and ANY `a ≠ b` distinct from `top4V`, `slope4 (polyFn P)` does not vanish identically
on `{f | f a = f b}`. -/
theorem exists_slope4_ne_zero_on_eq [Infinite K] {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (hirr : Irreducible P)
    {a b : Cube.Vertex 4} (hab : a ≠ b) (ha : a ≠ top4V) (hb : b ≠ top4V) :
    ∃ f : Cube.Vertex 4 → K, f a = f b ∧ slope4 (polyFn P) f ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨D, c, rfl⟩ := hP
  set P₀ := sliceCoeff D c 3 0
  set P₁ := sliceCoeff D c 3 1
  have hPeq : bracketPoly D c = cosetBasis (D.vtx 3) 0 * P₀ + cosetBasis (D.vtx 3) 1 * P₁ :=
    bracketPoly_eq_slice D c 3
  have hP₀_free : ∀ s, D.vtx 3 s ∉ P₀.vars := vars_sliceCoeff_disjoint D c 3 0
  have hP₁_free : ∀ s, D.vtx 3 s ∉ P₁.vars := vars_sliceCoeff_disjoint D c 3 1
  set q₀ := D.vtx 3 0
  set q₁ := D.vtx 3 1
  set q₂ := D.vtx 3 2
  set S : MvPolynomial (Cube.Vertex 4) K := -(X q₀ - X q₁) * P₀ - (X q₀ - X q₂) * P₁
  have hevalS (f : Cube.Vertex 4 → K) : MvPolynomial.eval f S = slope4 (polyFn (bracketPoly D c)) f := by
    have hfree (G : MvPolynomial (Cube.Vertex 4) K) (hG : ∀ s, D.vtx 3 s ∉ G.vars) (t : K) :
        MvPolynomial.eval (update f top4V t) G = MvPolynomial.eval f G := by
      rw [CubeType.eval_update_of_notMem_vars]; rw [← D.top_eq]; exact hG 3
    have hne0 : D.vtx 3 0 ≠ top4V := by rw [← D.top_eq]; exact D.vtx_ne_of_ne (by decide)
    have hne1 : D.vtx 3 1 ≠ top4V := by rw [← D.top_eq]; exact D.vtx_ne_of_ne (by decide)
    have hne2 : D.vtx 3 2 ≠ top4V := by rw [← D.top_eq]; exact D.vtx_ne_of_ne (by decide)
    unfold slope4 polyFn
    rw [hPeq]
    simp only [map_add, map_mul, cosetBasis, map_sub, eval_X, hfree P₀ hP₀_free, hfree P₁ hP₁_free,
      update_of_ne hne0, update_of_ne hne1, update_of_ne hne2, D.top_eq, update_self,
      S, map_neg, q₀, q₁, q₂]
    ring
  have hS_zero : ∀ f : Cube.Vertex 4 → K, f a = f b → MvPolynomial.eval f S = 0 := fun f hfab ↦ by
    rw [hevalS]; exact hall f hfab
  by_cases ha3 : D.cosetOf a = 3 <;> by_cases hb3 : D.cosetOf b = 3
  · have hpa : D.posOf a ≠ 3 := fun h ↦ ha (by rw [← D.vtx_cosetOf_posOf a, ha3, h, D.top_eq])
    have hpb : D.posOf b ≠ 3 := fun h ↦ hb (by rw [← D.vtx_cosetOf_posOf b, hb3, h, D.top_eq])
    have hpab : D.posOf a ≠ D.posOf b := fun h ↦ hab (by
      rw [← D.vtx_cosetOf_posOf a, ← D.vtx_cosetOf_posOf b, ha3, hb3, h])
    have ha_eq : a = D.vtx 3 (D.posOf a) := by rw [← ha3, D.vtx_cosetOf_posOf]
    have hb_eq : b = D.vtx 3 (D.posOf b) := by rw [← hb3, D.vtx_cosetOf_posOf]
    have hG_zero {G : MvPolynomial (Cube.Vertex 4) K}
        (h0 : ∀ f : Cube.Vertex 4 → K, MvPolynomial.eval f G = 0) : G = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero (α := MvPolynomial (Cube.Vertex 4) K)) fun f _ ↦ h0 f
    have hfree_upd (G : MvPolynomial (Cube.Vertex 4) K) (hG : ∀ s, D.vtx 3 s ∉ G.vars)
        (f : Cube.Vertex 4 → K) (x₀ x₁ x₂ : K) :
        MvPolynomial.eval (update (update (update f q₀ x₀) q₁ x₁) q₂ x₂) G = MvPolynomial.eval f G := by
      rw [CubeType.eval_update_of_notMem_vars (hG 2),
        CubeType.eval_update_of_notMem_vars (hG 1),
        CubeType.eval_update_of_notMem_vars (hG 0)]
    have hq01 : q₀ ≠ q₁ := D.vtx_ne_of_ne (by decide)
    have hq02 : q₀ ≠ q₂ := D.vtx_ne_of_ne (by decide)
    have hq12 : q₁ ≠ q₂ := D.vtx_ne_of_ne (by decide)
    have hpos : (D.posOf a = 0 ∧ D.posOf b = 1) ∨ (D.posOf a = 1 ∧ D.posOf b = 0) ∨
        (D.posOf a = 0 ∧ D.posOf b = 2) ∨ (D.posOf a = 2 ∧ D.posOf b = 0) ∨
        (D.posOf a = 1 ∧ D.posOf b = 2) ∨ (D.posOf a = 2 ∧ D.posOf b = 1) := by
      revert hpa hpb hpab; generalize D.posOf a = x; generalize D.posOf b = y
      fin_cases x <;> fin_cases y <;> decide
    have hkill01 (h1 : (a = q₀ ∧ b = q₁) ∨ (a = q₁ ∧ b = q₀)) : False := by
      have hP1 : P₁ = 0 := hG_zero fun f ↦ by
        have h := hS_zero (update (update (update f q₀ 0) q₁ 0) q₂ 1) (by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq01, hq02, hq12])
        simp only [S, map_sub, map_mul, map_neg, eval_X, hfree_upd P₀ hP₀_free, hfree_upd P₁ hP₁_free,
          update_self, update_of_ne hq02, update_of_ne hq12, update_of_ne hq01] at h
        simpa using h
      exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr hq01
        ⟨(X q₂ - X (D.vtx 3 3)) * P₀, by rw [hPeq, hP1, mul_zero, add_zero, cosetBasis]; ring⟩
    have hkill02 (h1 : (a = q₀ ∧ b = q₂) ∨ (a = q₂ ∧ b = q₀)) : False := by
      have hP0 : P₀ = 0 := hG_zero fun f ↦ by
        have h := hS_zero (update (update (update f q₀ 0) q₁ 1) q₂ 0) (by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq01, hq02, hq12])
        simp only [S, map_sub, map_mul, map_neg, eval_X, hfree_upd P₀ hP₀_free, hfree_upd P₁ hP₁_free,
          update_self, update_of_ne hq02, update_of_ne hq12, update_of_ne hq01] at h
        simpa using h
      exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr hq02
        ⟨(X q₁ - X (D.vtx 3 3)) * P₁, by rw [hPeq, hP0, mul_zero, zero_add, cosetBasis]; ring⟩
    have hkill12 (h1 : (a = q₁ ∧ b = q₂) ∨ (a = q₂ ∧ b = q₁)) : False := by
      have hP01 : P₀ + P₁ = 0 := hG_zero fun f ↦ by
        have h := hS_zero (update (update (update f q₀ 0) q₁ 1) q₂ 1) (by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq12])
        simp only [S, map_sub, map_mul, map_neg, eval_X, hfree_upd P₀ hP₀_free,
          hfree_upd P₁ hP₁_free, update_self, update_of_ne hq02, update_of_ne hq12,
          update_of_ne hq01] at h
        rw [map_add]; linear_combination h
      have hP1eq : P₁ = -P₀ := eq_neg_of_add_eq_zero_right hP01
      exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr hq12
        ⟨-(X q₀ - X (D.vtx 3 3)) * P₀, by
          simp only [hPeq, hP1eq, cosetBasis, q₀, q₁, q₂]; ring⟩
    rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hkill01 (Or.inl ⟨by rw [ha_eq, h1], by rw [hb_eq, h2]⟩)
    · exact hkill01 (Or.inr ⟨by rw [ha_eq, h1], by rw [hb_eq, h2]⟩)
    · exact hkill02 (Or.inl ⟨by rw [ha_eq, h1], by rw [hb_eq, h2]⟩)
    · exact hkill02 (Or.inr ⟨by rw [ha_eq, h1], by rw [hb_eq, h2]⟩)
    · exact hkill12 (Or.inl ⟨by rw [ha_eq, h1], by rw [hb_eq, h2]⟩)
    · exact hkill12 (Or.inr ⟨by rw [ha_eq, h1], by rw [hb_eq, h2]⟩)
  · have hns : vxor a b ∉ H := fun hm ↦ hb3 (ha3 ▸ ((D.vxor_mem_iff hH a b).mp hm).symm)
    obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_solveDet4
      (exists_solveDet4_ne_zero_of_irreducible (degreeOf_le_one_of_memBracketSpan ⟨D, c, rfl⟩)
        hirr (mem_vars_of_memBracketSpan_ne_zero ⟨D, c, rfl⟩ hirr.ne_zero top4V) hb
        (mem_vars_of_memBracketSpan_ne_zero ⟨D, c, rfl⟩ hirr.ne_zero b)).choose_spec
    obtain ⟨f', hfab, -, hsl, -⟩ := exists_eq_of_not_sameCoset hH ⟨D, c, rfl⟩ hns f
    exact hf (hsl ▸ hall f' hfab)
  · have hns : vxor a b ∉ H := fun hm ↦ ha3 (hb3 ▸ (D.vxor_mem_iff hH a b).mp hm)
    obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_solveDet4
      (exists_solveDet4_ne_zero_of_irreducible (degreeOf_le_one_of_memBracketSpan ⟨D, c, rfl⟩)
        hirr (mem_vars_of_memBracketSpan_ne_zero ⟨D, c, rfl⟩ hirr.ne_zero top4V) ha
        (mem_vars_of_memBracketSpan_ne_zero ⟨D, c, rfl⟩ hirr.ne_zero a)).choose_spec
    obtain ⟨f', hfab, -, hsl, -⟩ := exists_eq_of_not_sameCoset hH ⟨D, c, rfl⟩ hns f
    exact hf (hsl ▸ hall f' hfab)
  · have hne3 (v : Cube.Vertex 4) (hv3 : D.cosetOf v ≠ 3) (s : Fin 4) : v ≠ D.vtx 3 s := fun h ↦
      hv3 (by rw [h, D.cosetOf_vtx])
    have hq01 : q₀ ≠ q₁ := D.vtx_ne_of_ne (by decide)
    have hq02 : q₀ ≠ q₂ := D.vtx_ne_of_ne (by decide)
    have hq12 : q₁ ≠ q₂ := D.vtx_ne_of_ne (by decide)
    have hfree_upd (G : MvPolynomial (Cube.Vertex 4) K) (hG : ∀ s, D.vtx 3 s ∉ G.vars)
        (f : Cube.Vertex 4 → K) (x₀ x₁ x₂ : K) :
        MvPolynomial.eval (update (update (update f q₀ x₀) q₁ x₁) q₂ x₂) G = MvPolynomial.eval f G := by
      rw [CubeType.eval_update_of_notMem_vars (hG 2),
        CubeType.eval_update_of_notMem_vars (hG 1),
        CubeType.eval_update_of_notMem_vars (hG 0)]
    have hP0_eq : ∀ f : Cube.Vertex 4 → K, f a = f b → MvPolynomial.eval f P₀ = 0 := fun f hfab ↦ by
      have h := hS_zero (update (update (update f q₀ 0) q₁ 1) q₂ 0) (by
        simp [q₀, q₁, q₂, hne3 a ha3, hne3 b hb3, hfab])
      simp only [S, map_sub, map_mul, map_neg, eval_X, hfree_upd P₀ hP₀_free, hfree_upd P₁ hP₁_free,
        update_self, update_of_ne hq02, update_of_ne hq12, update_of_ne hq01] at h
      simpa using h
    have hP1_eq : ∀ f : Cube.Vertex 4 → K, f a = f b → MvPolynomial.eval f P₁ = 0 := fun f hfab ↦ by
      have h := hS_zero (update (update (update f q₀ 0) q₁ 0) q₂ 1) (by
        simp [q₀, q₁, q₂, hne3 a ha3, hne3 b hb3, hfab])
      simp only [S, map_sub, map_mul, map_neg, eval_X, hfree_upd P₀ hP₀_free, hfree_upd P₁ hP₁_free,
        update_self, update_of_ne hq02, update_of_ne hq12, update_of_ne hq01] at h
      simpa using h
    have hdvd : X a - X b ∣ bracketPoly D c := by
      refine dvd_sub_of_eval_eq_zero_on_eq hab fun f ↦ ?_
      by_cases hfab : f a = f b
      · left; rw [hPeq, map_add, map_mul, map_mul, hP0_eq f hfab, hP1_eq f hfab]; ring
      · exact Or.inr hfab
    exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr hab hdvd

/-! ## Non-top coset collapse lemma -/

/-- **Non-top coset collapse**: if `a, b, u` are three distinct vertices in the SAME non-top coset
of `H`, then on `{f | f a = f b}`, `solve4 (polyFn P) f` is independent of `f u`! -/
theorem solve4_update_eq_of_sameCoset_eq {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    {a b u : Cube.Vertex 4} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (h1 : vxor a b ∈ H) (h2 : vxor a u ∈ H) (hnt : vxor a top4V ∉ H)
    {f : Cube.Vertex 4 → K} (hfab : f a = f b) (z : K)
    (hs1 : slope4 (polyFn P) f ≠ 0) (hs2 : slope4 (polyFn P) (update f u z) ≠ 0) :
    solve4 (polyFn P) (update f u z) = solve4 (polyFn P) f := by
  classical
  obtain ⟨D₀, c₀, hP0⟩ := hP
  set r₀ := D₀.cosetOf a
  have hr₀3 : r₀ ≠ 3 := fun h ↦ hnt ((D₀.vxor_mem_iff hH a top4V).mpr (by rw [D₀.cosetOf_top4V]; exact h))
  have hb_r : D₀.cosetOf b = r₀ := ((D₀.vxor_mem_iff hH a b).mp h1).symm
  have hu_r : D₀.cosetOf u = r₀ := ((D₀.vxor_mem_iff hH a u).mp h2).symm
  have hpa_pb : D₀.posOf a ≠ D₀.posOf b := fun h ↦ hab (by
    rw [← D₀.vtx_cosetOf_posOf a, ← D₀.vtx_cosetOf_posOf b, hb_r, h])
  have hpa_pu : D₀.posOf a ≠ D₀.posOf u := fun h ↦ hau (by
    rw [← D₀.vtx_cosetOf_posOf a, ← D₀.vtx_cosetOf_posOf u, hu_r, h])
  have hpb_pu : D₀.posOf b ≠ D₀.posOf u := fun h ↦ hbu (by
    rw [← D₀.vtx_cosetOf_posOf b, ← D₀.vtx_cosetOf_posOf u, hb_r, hu_r, h])
  have hex3 : ∃ s₃ : Fin 4, s₃ ≠ D₀.posOf a ∧ s₃ ≠ D₀.posOf b ∧ s₃ ≠ D₀.posOf u := by
    revert hpa_pb hpa_pu hpb_pu
    generalize D₀.posOf a = x; generalize D₀.posOf b = y; generalize D₀.posOf u = w
    fin_cases x <;> fin_cases y <;> fin_cases w <;> decide
  obtain ⟨s₃, hs3a, hs3b, hs3u⟩ := hex3
  let σ₀ : Fin 4 → Fin 4 := ![D₀.posOf a, D₀.posOf b, D₀.posOf u, s₃]
  have hσ₀_inj : Function.Injective σ₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [σ₀, hs3a.symm, hs3b.symm, hs3u.symm,
      hpa_pb.symm, hpa_pu.symm, hpb_pu.symm]
  let σe : Equiv.Perm (Fin 4) := Equiv.ofBijective σ₀ ⟨hσ₀_inj, Finite.injective_iff_surjective.mp hσ₀_inj⟩
  let D : CosetDecomp H := D₀.permute (Equiv.refl _) rfl (fun r ↦ if r = r₀ then σe else Equiv.refl _)
    (by simp [hr₀3.symm])
  have hDa : D.vtx r₀ 0 = a := by
    change D₀.vtx ((Equiv.refl _) r₀) ((if r₀ = r₀ then σe else Equiv.refl _) 0) = a
    simp only [Equiv.refl_apply, ↓reduceIte, σe, Equiv.ofBijective_apply, σ₀, Matrix.cons_val_zero]
    exact D₀.vtx_cosetOf_posOf a
  have hDb : D.vtx r₀ 1 = b := by
    change D₀.vtx ((Equiv.refl _) r₀) ((if r₀ = r₀ then σe else Equiv.refl _) 1) = b
    simp only [Equiv.refl_apply, ↓reduceIte, σe, Equiv.ofBijective_apply, σ₀, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [← hb_r]; exact D₀.vtx_cosetOf_posOf b
  have hDu : D.vtx r₀ 2 = u := by
    change D₀.vtx ((Equiv.refl _) r₀) ((if r₀ = r₀ then σe else Equiv.refl _) 2) = u
    simp only [Equiv.refl_apply, ↓reduceIte, σe, Equiv.ofBijective_apply, σ₀]
    change D₀.vtx r₀ (D₀.posOf u) = u
    rw [← hu_r]; exact D₀.vtx_cosetOf_posOf u
  obtain ⟨c, hc⟩ := (memBracketSpan_iff_of_decomp hH D P).mp ⟨D₀, c₀, hP0⟩
  set Q₀ := sliceCoeff D c r₀ 0
  set Q₁ := sliceCoeff D c r₀ 1
  have hPeq : P = cosetBasis (D.vtx r₀) 0 * Q₀ + cosetBasis (D.vtx r₀) 1 * Q₁ := by
    rw [hc]; exact bracketPoly_eq_slice D c r₀
  have hu_top : u ≠ top4V := fun h ↦ hnt (h ▸ h2)
  have hQ1_u (t : K) (g : Cube.Vertex 4 → K) :
      MvPolynomial.eval (update g u t) Q₁ = MvPolynomial.eval g Q₁ := by
    rw [CubeType.eval_update_of_notMem_vars]; rw [← hDu]; exact vars_sliceCoeff_disjoint D c r₀ 1 2
  set w := D.vtx r₀ 3
  have ha_top : a ≠ top4V := fun h ↦ hnt (by rw [h, vxor_self]; exact hH.1)
  have hb_top : b ≠ top4V := fun h ↦ hnt (by rw [← h]; exact h1)
  have hw_top : w ≠ top4V := fun h ↦ hr₀3 (by
    have := D.cosetOf_vtx r₀ 3
    rw [show D.vtx r₀ 3 = top4V from h, D.cosetOf_top4V] at this
    exact this.symm)
  have hval (g : Cube.Vertex 4 → K) (hgab : g a = g b) (t : K) :
      polyFn P (update g top4V t) =
        (g a - g u) * (g a - g w) * MvPolynomial.eval (update g top4V t) Q₁ := by
    unfold polyFn
    rw [hPeq, map_add, map_mul, map_mul, eval_cosetBasis, eval_cosetBasis]
    have hw_upd : update g top4V t (D.vtx r₀ 3) = g w := update_of_ne hw_top t g
    simp only [hDa, hDb, hDu, hw_upd, update_of_ne ha_top, update_of_ne hb_top, update_of_ne hu_top,
      hgab, sub_self, zero_mul, zero_add]
  have hgu_ab : (update f u z) a = (update f u z) b := by
    rw [update_of_ne hau, update_of_ne hbu, hfab]
  have hQ1_same (t : K) :
      MvPolynomial.eval (update (update f u z) top4V t) Q₁ =
        MvPolynomial.eval (update f top4V t) Q₁ := by
    rw [update_comm hu_top, hQ1_u]
  have hsol_spec := (solve4_spec (multiAffine4_of_memBracketSpan ⟨D₀, c₀, hP0⟩) f hs1
    (solve4 (polyFn P) f)).2 rfl
  have hf_val := hval f hfab (solve4 (polyFn P) f)
  rw [hsol_spec] at hf_val
  have hfac_ne : (f a - f u) * (f a - f w) ≠ 0 := by
    intro h0
    apply hs1
    unfold slope4
    rw [hval f hfab 1, hval f hfab 0, h0]
    ring
  have hQ1_root : MvPolynomial.eval (update f top4V (solve4 (polyFn P) f)) Q₁ = 0 :=
    (mul_eq_zero.mp hf_val.symm).resolve_left hfac_ne
  exact ((solve4_spec (multiAffine4_of_memBracketSpan ⟨D₀, c₀, hP0⟩) (update f u z) hs2 _).1
    (by rw [hval (update f u z) hgu_ab (solve4 (polyFn P) f), hQ1_same, hQ1_root, mul_zero])).symm

/-! ## Lower-facet extension lemma (for proving `upperA4 Q l1 ≠ 0` on `H_{A=B}`) -/

private theorem exists_free_pair_killing_B0 [Infinite K] (c₀ c₁ : K) :
    ∃ x : K, (c₀ - c₁) * (x - x) = 0 ∧ (c₀ - x) * (c₁ - x) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({c₀, c₁} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, by ring, mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx.1)) (sub_ne_zero.mpr (Ne.symm hx.2))⟩

private theorem exists_free_pair_killing_B1 (c₀ c₁ : K) (hne : c₀ ≠ c₁) :
    ∃ x y : K, (c₀ - c₁) * (x - y) ≠ 0 ∧ (c₀ - x) * (c₁ - y) = 0 :=
  ⟨c₀, c₀ + 1, mul_ne_zero (sub_ne_zero.mpr hne) (by intro h; exact one_ne_zero (by linear_combination -h)),
    by ring⟩

/-- **Lower-facet extension lemma** (characteristic-free over any infinite field `K`!):
Suppose `P ∈ MemBracketSpan H` is irreducible, and `k : Fin 4` is a coordinate with
`∃ h ∈ H, h k = true` (so every coset splits `2 + 2` across `{v k = false}` and `{v k = true}`).
Given ANY assignment `c` to `{v | v k = false}` such that AT MOST ONE coset has its two vertices
in `{v k = false}` assigned equal values, there exists an extension `f : Cube.Vertex 4 → K` of `c`
with `slope4 (polyFn P) f ≠ 0`! -/
theorem exists_slope4_ne_zero_of_fixed_facet [Infinite K] {H : Finset (Cube.Vertex 4)}
    (hH : IsSubspace2D H) {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    (hirr : Irreducible P) {k : Fin 4} (hk : ∃ h ∈ H, h k = true)
    (c : {v : Cube.Vertex 4 // v k = false} → K)
    (huniq : ∃ r_bad : Cube.Vertex 4, ∀ u v : {v : Cube.Vertex 4 // v k = false},
      u ≠ v → vxor u.1 v.1 ∈ H → c u = c v → vxor u.1 r_bad ∈ H) :
    ∃ f : Cube.Vertex 4 → K, (∀ v (hv : v k = false), f v = c ⟨v, hv⟩) ∧
      slope4 (polyFn P) f ≠ 0 := by
  classical
  obtain ⟨D₀, c₀, hP0⟩ := hP
  obtain ⟨h₁, hh₁, hh₁k⟩ := hk
  have hsplit_coset (r : Fin 4) :
      ∃ σ : Equiv.Perm (Fin 4), (D₀.vtx r (σ 0)) k = false ∧ (D₀.vtx r (σ 1)) k = false ∧
        (D₀.vtx r (σ 2)) k = true ∧ (D₀.vtx r (σ 3)) k = true ∧ (r = 3 → σ 3 = 3) := by
    let F := Finset.univ.filter fun s : Fin 4 ↦ (D₀.vtx r s) k = false
    let T := Finset.univ.filter fun s : Fin 4 ↦ (D₀.vtx r s) k = true
    let flip : Fin 4 → Fin 4 := fun s ↦ D₀.posOf (vxor (D₀.vtx r s) h₁)
    have hflip_vtx (s : Fin 4) : D₀.vtx r (flip s) = vxor (D₀.vtx r s) h₁ := by
      have hcos : D₀.cosetOf (vxor (D₀.vtx r s) h₁) = r := by
        have hm : vxor (D₀.vtx r s) (vxor (D₀.vtx r s) h₁) ∈ H := by
          rw [vxor_cancel_left]; exact hh₁
        have heq := (D₀.vxor_mem_iff hH _ _).mp hm
        rw [D₀.cosetOf_vtx] at heq
        exact heq.symm
      have hv := D₀.vtx_cosetOf_posOf (vxor (D₀.vtx r s) h₁)
      rwa [hcos] at hv
    have hflip_k (s : Fin 4) : (D₀.vtx r (flip s)) k = !(D₀.vtx r s) k := by
      rw [hflip_vtx]; simp [vxor, hh₁k]
    have hflip_inj : Function.Injective flip := fun s₁ s₂ h ↦ by
      have := congrArg (fun x ↦ vxor (D₀.vtx r x) h₁) h
      simp only [hflip_vtx, vxor_assoc, vxor_self, vxor_vzero] at this
      exact (D₀.vtx_inj this).2
    have hFT : F.card = T.card := by
      have h1 : F.image flip ⊆ T := fun t ht ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
        simp only [F, T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [hflip_k, hs]; rfl
      have h2 : T.image flip ⊆ F := fun t ht ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
        simp only [F, T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [hflip_k, hs]; rfl
      have hc1 := (Finset.card_image_of_injective F hflip_inj).symm.trans_le (Finset.card_le_card h1)
      have hc2 := (Finset.card_image_of_injective T hflip_inj).symm.trans_le (Finset.card_le_card h2)
      omega
    have hsum : F.card + T.card = 4 := by
      have hd : Disjoint F T := Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ by simp [h1] at h2
      have hu : F ∪ T = Finset.univ := by ext s; simp [F, T]
      rw [← Finset.card_union_of_disjoint hd, hu]; decide
    have hFc : F.card = 2 := by omega
    have hTc : T.card = 2 := by omega
    obtain ⟨f₀, f₁, hfne, hFeq⟩ := Finset.card_eq_two.mp hFc
    obtain ⟨t₀, t₁, htne, hTeq⟩ := Finset.card_eq_two.mp hTc
    have h3T : r = 3 → (3 : Fin 4) ∈ T := fun hr ↦ by
      subst hr; simp [T, D₀.top_eq, top4V]
    let p₂ := if r = 3 ∧ t₀ = 3 then t₁ else t₀
    let p₃ := if r = 3 ∧ t₀ = 3 then t₀ else t₁
    have hp_set : ({p₂, p₃} : Finset (Fin 4)) = T := by
      by_cases h : r = 3 ∧ t₀ = 3
      · simp only [p₂, p₃, h, and_self, ↓reduceIte, hTeq]; rw [Finset.pair_comm]
      · simp only [p₂, p₃, h, ↓reduceIte, hTeq]
    have hp_ne : p₂ ≠ p₃ := by
      by_cases h : r = 3 ∧ t₀ = 3
      · dsimp only [p₂, p₃]; rw [if_pos h, if_pos h]; exact htne.symm
      · dsimp only [p₂, p₃]; rw [if_neg h, if_neg h]; exact htne
    have hp3 : r = 3 → p₃ = 3 := fun hr ↦ by
      have hmem : (3 : Fin 4) ∈ ({t₀, t₁} : Finset (Fin 4)) := hTeq ▸ h3T hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · simp [p₃, hr, h0.symm]
      · by_cases ht0 : t₀ = 3
        · exact absurd (ht0.trans h1) htne
        · simp [p₃, ht0, h1.symm]
    have hf₀F : (D₀.vtx r f₀) k = false := by
      have : f₀ ∈ F := by rw [hFeq]; simp
      exact (Finset.mem_filter.mp this).2
    have hf₁F : (D₀.vtx r f₁) k = false := by
      have : f₁ ∈ F := by rw [hFeq]; simp
      exact (Finset.mem_filter.mp this).2
    have hp₂T : (D₀.vtx r p₂) k = true := by
      have : p₂ ∈ T := by rw [← hp_set]; simp
      exact (Finset.mem_filter.mp this).2
    have hp₃T : (D₀.vtx r p₃) k = true := by
      have : p₃ ∈ T := by rw [← hp_set]; simp
      exact (Finset.mem_filter.mp this).2
    let arr : Fin 4 → Fin 4 := ![f₀, f₁, p₂, p₃]
    have harr_inj : Function.Injective arr := fun i j hij ↦ by
      have hft (x y : Fin 4) (hx : (D₀.vtx r x) k = false) (hy : (D₀.vtx r y) k = true) : x ≠ y :=
        fun h ↦ by rw [h] at hx; simp [hx] at hy
      have h02 := hft f₀ p₂ hf₀F hp₂T
      have h03 := hft f₀ p₃ hf₀F hp₃T
      have h12 := hft f₁ p₂ hf₁F hp₂T
      have h13 := hft f₁ p₃ hf₁F hp₃T
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (by simp [arr, hfne, hfne.symm, hp_ne, hp_ne.symm,
          h02, h03, h12, h13, h02.symm, h03.symm, h12.symm, h13.symm])
    exact ⟨Equiv.ofBijective arr ⟨harr_inj, Finite.injective_iff_surjective.mp harr_inj⟩,
      hf₀F, hf₁F, hp₂T, hp₃T, hp3⟩
  choose σ hσ0 hσ1 hσ2 hσ3 hσtop using hsplit_coset
  let D : CosetDecomp H := D₀.permute (Equiv.refl _) rfl σ (hσtop 3 rfl)
  obtain ⟨coeff, hPeq⟩ := (memBracketSpan_iff_of_decomp hH D P).mp ⟨D₀, c₀, hP0⟩
  let c0 : Fin 4 → K := fun r ↦ c ⟨D.vtx r 0, hσ0 r⟩
  let c1 : Fin 4 → K := fun r ↦ c ⟨D.vtx r 1, hσ1 r⟩
  obtain ⟨r_bad_v, hbad⟩ := huniq
  let r_bad : Fin 4 := D.cosetOf r_bad_v
  have hgood (r : Fin 4) (hr : r ≠ r_bad) : c0 r ≠ c1 r := by
    intro heq
    have hne : (⟨D.vtx r 0, hσ0 r⟩ : {v : Cube.Vertex 4 // v k = false}) ≠ ⟨D.vtx r 1, hσ1 r⟩ :=
      fun h ↦ D.vtx_ne_of_ne (r₁ := r) (s₁ := 0) (r₂ := r) (s₂ := 1)
        (fun hp ↦ (by decide : (0 : Fin 4) ≠ 1) (Prod.mk.inj hp).2) (Subtype.ext_iff.mp h)
    have hm := hbad ⟨D.vtx r 0, hσ0 r⟩ ⟨D.vtx r 1, hσ1 r⟩ hne (D.same_coset r 0 1) heq
    have := (D.vxor_mem_iff hH _ _).mp hm
    rw [D.cosetOf_vtx] at this
    exact hr this
  have hex_e : ∃ e : Fin 4 → Fin 2, coeff e ≠ 0 ∧ (c0 r_bad = c1 r_bad → e r_bad = 1) := by
    by_cases hceq : c0 r_bad = c1 r_bad
    · by_contra hall
      push Not at hall
      have hQ1 : sliceCoeff D coeff r_bad 1 = 0 := by
        unfold sliceCoeff
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have h0 : coeff e.1 = 0 := by
          by_contra hne
          exact (hall e.1 hne).2 e.2
        simp [h0]
      have hdvd : X (D.vtx r_bad 0) - X (D.vtx r_bad 1) ∣ P := by
        refine ⟨(X (D.vtx r_bad 2) - X (D.vtx r_bad 3)) * sliceCoeff D coeff r_bad 0, ?_⟩
        rw [hPeq, bracketPoly_eq_slice D coeff r_bad, hQ1, mul_zero, add_zero, cosetBasis]
        ring
      exact not_dvd_sub_of_irreducible ⟨D, coeff, hPeq⟩ hirr
        (D.vtx_ne_of_ne (fun hp ↦ (by decide : (0 : Fin 4) ≠ 1) (Prod.mk.inj hp).2)) hdvd
    · have hex : ∃ e, coeff e ≠ 0 := by
        by_contra hall; push Not at hall
        apply hirr.ne_zero
        rw [hPeq]; unfold bracketPoly
        exact Finset.sum_eq_zero fun e _ ↦ by simp [hall e]
      obtain ⟨e, he⟩ := hex
      exact ⟨e, he, fun h ↦ absurd h hceq⟩
  obtain ⟨e₀, he₀, he₀_bad⟩ := hex_e
  have hfree_r (r : Fin 4) (hr : r ≠ 3) :
      ∃ x y : K,
        (if e₀ r = 0 then (c0 r - c1 r) * (x - y) ≠ 0 ∧ (c0 r - x) * (c1 r - y) = 0
         else (c0 r - c1 r) * (x - y) = 0 ∧ (c0 r - x) * (c1 r - y) ≠ 0) := by
    by_cases he : e₀ r = 0
    · have hne : c0 r ≠ c1 r := by
        by_cases hrb : r = r_bad
        · subst hrb; intro hc; exact (by decide : (0 : Fin 2) ≠ 1) (he.symm.trans (he₀_bad hc))
        · exact hgood r hrb
      obtain ⟨x, y, h1, h2⟩ := exists_free_pair_killing_B1 (c0 r) (c1 r) hne
      exact ⟨x, y, by simp [he, h1, h2]⟩
    · obtain ⟨x, -, h2⟩ := exists_free_pair_killing_B0 (c0 r) (c1 r)
      exact ⟨x, x, by simp [he, h2]⟩
  choose xval yval hxy using hfree_r
  let f_of (x3 : K) : Cube.Vertex 4 → K := fun v ↦
    let r := D.cosetOf v
    let s := D.posOf v
    match s with
    | 0 => c0 r
    | 1 => c1 r
    | 2 => if h : r = 3 then x3 else xval r h
    | 3 => if h : r = 3 then 0 else yval r h
  have hf_ext (x3 : K) (v : Cube.Vertex 4) (hv : v k = false) : f_of x3 v = c ⟨v, hv⟩ := by
    have hpos : D.posOf v = 0 ∨ D.posOf v = 1 := by
      have h2 : (D.vtx (D.cosetOf v) 2) k = true := hσ2 (D.cosetOf v)
      have h3 : (D.vtx (D.cosetOf v) 3) k = true := hσ3 (D.cosetOf v)
      have hdv : D.vtx (D.cosetOf v) (D.posOf v) = v := D.vtx_cosetOf_posOf v
      generalize hp : D.posOf v = s at hdv
      fin_cases s
      · left; rfl
      · right; rfl
      · exfalso; change D.vtx (D.cosetOf v) 2 = v at hdv; rw [hdv, hv] at h2; exact Bool.false_ne_true h2
      · exfalso; change D.vtx (D.cosetOf v) 3 = v at hdv; rw [hdv, hv] at h3; exact Bool.false_ne_true h3
    rcases hpos with h0 | h1
    · simp only [f_of, h0, c0]
      have hv0 : D.vtx (D.cosetOf v) 0 = v := by rw [← h0]; exact D.vtx_cosetOf_posOf v
      exact congrArg c (Subtype.ext hv0)
    · simp only [f_of, h1, c1]
      have hv1 : D.vtx (D.cosetOf v) 1 = v := by rw [← h1]; exact D.vtx_cosetOf_posOf v
      exact congrArg c (Subtype.ext hv1)
  have hval_r (x3 : K) (r : Fin 4) (hr : r ≠ 3) (b : Fin 2) :
      MvPolynomial.eval (f_of x3) (cosetBasis (D.vtx r) b) =
        if b = 0 then (c0 r - c1 r) * (xval r hr - yval r hr)
        else (c0 r - xval r hr) * (c1 r - yval r hr) := by
    rw [eval_cosetBasis]
    fin_cases b <;> simp [f_of, D.cosetOf_vtx, D.posOf_vtx, hr]
  have hzero_other (x3 : K) (r : Fin 4) (hr : r ≠ 3) (b : Fin 2) (hb : b ≠ e₀ r) :
      MvPolynomial.eval (f_of x3) (cosetBasis (D.vtx r) b) = 0 := by
    rw [hval_r x3 r hr b]
    have hspec := hxy r hr
    by_cases he : e₀ r = 0
    · have hb1 : b = 1 := by revert hb he; generalize e₀ r = z; fin_cases b <;> fin_cases z <;> decide
      simp only [he, ↓reduceIte] at hspec
      simp [hb1, hspec.2]
    · have he1 : e₀ r = 1 := by revert he; generalize e₀ r = z; fin_cases z <;> decide
      have hb0 : b = 0 := by revert hb he1; generalize e₀ r = z; fin_cases b <;> fin_cases z <;> decide
      simp only [he, ↓reduceIte] at hspec
      simp [hb0, hspec.1]
  have hnz_e0 (x3 : K) : ∏ r ∈ Finset.univ.erase (3 : Fin 4),
      MvPolynomial.eval (f_of x3) (cosetBasis (D.vtx r) (e₀ r)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    have hr3 : r ≠ 3 := Finset.ne_of_mem_erase hr
    rw [hval_r x3 r hr3 (e₀ r)]
    have hspec := hxy r hr3
    by_cases he : e₀ r = 0
    · simp only [he, ↓reduceIte] at hspec ⊢; exact hspec.1
    · simp only [he, ↓reduceIte] at hspec ⊢; exact hspec.2
  set Pprod := ∏ r ∈ Finset.univ.erase (3 : Fin 4),
    MvPolynomial.eval (f_of 0) (cosetBasis (D.vtx r) (e₀ r))
  have hPprod_eq (x3 : K) :
      ∏ r ∈ Finset.univ.erase (3 : Fin 4), MvPolynomial.eval (f_of x3) (cosetBasis (D.vtx r) (e₀ r)) = Pprod := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [hval_r x3 r (Finset.ne_of_mem_erase hr), hval_r 0 r (Finset.ne_of_mem_erase hr)]
  have hPprod_ne : Pprod ≠ 0 := hnz_e0 0
  set α₀ := coeff (update e₀ 3 0)
  set α₁ := coeff (update e₀ 3 1)
  have hslope_eq (x3 : K) :
      slope4 (polyFn P) (f_of x3) = Pprod * (-(α₀ * (c0 3 - c1 3)) - α₁ * (c0 3 - x3)) := by
    have hev_top (t : K) : polyFn P (update (f_of x3) top4V t) =
        Pprod * (α₀ * ((c0 3 - c1 3) * (x3 - t)) + α₁ * ((c0 3 - x3) * (c1 3 - t))) := by
      rw [hPeq]
      simp only [polyFn, bracketPoly, bracketProd, map_sum, map_mul, eval_C, map_prod]
      have hupd_r (r : Fin 4) (hr : r ≠ 3) (b : Fin 2) :
          MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx r) b) =
            MvPolynomial.eval (f_of x3) (cosetBasis (D.vtx r) b) := by
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (vars_cosetBasis_subset (D.vtx r) b hv)
        rw [update_of_ne (by rw [← D.top_eq]; exact D.vtx_ne_of_ne fun h ↦ hr (Prod.mk.inj h).1)]
      have hsum_collapse :
          ∑ e : Fin 4 → Fin 2, coeff e * ∏ r : Fin 4, MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx r) (e r)) =
          ∑ b : Fin 2, coeff (update e₀ 3 b) *
            ∏ r : Fin 4, MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx r) (update e₀ 3 b r)) := by
        rw [← Finset.sum_subset (s₁ := {update e₀ 3 0, update e₀ 3 1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (fun h ↦ by have := congrFun h 3; simp at this), Fin.sum_univ_two]
        · intro e _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hex : ∃ r : Fin 4, r ≠ 3 ∧ e r ≠ e₀ r := by
            by_contra hall; push Not at hall
            generalize he3 : e 3 = z
            fin_cases z
            · apply hnot.1; funext r; by_cases hr : r = 3
              · subst hr; simp [he3]
              · simp [hr, hall r hr]
            · apply hnot.2; funext r; by_cases hr : r = 3
              · subst hr; simp [he3]
              · simp [hr, hall r hr]
          obtain ⟨r, hr, hne⟩ := hex
          rw [mul_eq_zero]; right
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hupd_r r hr, hzero_other x3 r hr _ hne])
      rw [hsum_collapse, Fin.sum_univ_two]
      have hterm (b : Fin 2) :
          ∏ r : Fin 4, MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx r) (update e₀ 3 b r)) =
            MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx 3) b) * Pprod := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (3 : Fin 4)), update_self]
        congr 1
        rw [← hPprod_eq x3]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [update_of_ne (Finset.ne_of_mem_erase hr), hupd_r r (Finset.ne_of_mem_erase hr)]
      rw [hterm 0, hterm 1]
      have h0 : D.vtx 3 0 ≠ top4V := by rw [← D.top_eq]; exact D.vtx_ne_of_ne (by decide)
      have h1 : D.vtx 3 1 ≠ top4V := by rw [← D.top_eq]; exact D.vtx_ne_of_ne (by decide)
      have h2 : D.vtx 3 2 ≠ top4V := by rw [← D.top_eq]; exact D.vtx_ne_of_ne (by decide)
      have htop_b0 : MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx 3) 0) = (c0 3 - c1 3) * (x3 - t) := by
        rw [eval_cosetBasis]
        simp [h0, h1, h2, D.top_eq, f_of, D.cosetOf_vtx, D.posOf_vtx]
      have htop_b1 : MvPolynomial.eval (update (f_of x3) top4V t) (cosetBasis (D.vtx 3) 1) = (c0 3 - x3) * (c1 3 - t) := by
        rw [eval_cosetBasis]
        simp [h0, h1, h2, D.top_eq, f_of, D.cosetOf_vtx, D.posOf_vtx]
      rw [htop_b0, htop_b1]; ring
    unfold slope4
    rw [hev_top 1, hev_top 0]
    ring
  by_cases hα1 : α₁ = 0
  · have he3 : e₀ 3 = 0 := by
      by_contra h
      have h1 : e₀ 3 = 1 := by revert h; generalize e₀ 3 = z; fin_cases z <;> decide
      have : update e₀ 3 1 = e₀ := update_eq_self_iff.mpr h1.symm
      change coeff (update e₀ 3 1) = 0 at hα1
      rw [this] at hα1
      exact he₀ hα1
    have hα0 : α₀ ≠ 0 := by
      have : update e₀ 3 0 = e₀ := update_eq_self_iff.mpr he3.symm
      change coeff (update e₀ 3 0) ≠ 0
      rwa [this]
    have hc3 : c0 3 ≠ c1 3 := by
      by_cases h3b : (3 : Fin 4) = r_bad
      · intro hceq; have := he₀_bad (h3b ▸ hceq); rw [← h3b, he3] at this; exact (by decide : (0 : Fin 2) ≠ 1) this
      · exact hgood 3 h3b
    refine ⟨f_of 0, hf_ext 0, ?_⟩
    rw [hslope_eq 0, hα1, zero_mul, sub_zero]
    exact mul_ne_zero hPprod_ne (neg_ne_zero.mpr (mul_ne_zero hα0 (sub_ne_zero.mpr hc3)))
  · by_cases h0 : -(α₀ * (c0 3 - c1 3)) - α₁ * (c0 3 - c0 3) = 0
    · refine ⟨f_of (c0 3 + 1), hf_ext (c0 3 + 1), ?_⟩
      rw [hslope_eq (c0 3 + 1)]
      refine mul_ne_zero hPprod_ne fun h1 ↦ hα1 ?_
      linear_combination h1 - h0
    · refine ⟨f_of (c0 3), hf_ext (c0 3), ?_⟩
      rw [hslope_eq (c0 3)]
      exact mul_ne_zero hPprod_ne h0

/-! ## The 3-matching non-collapse lemma (for the two facet-split subspaces) -/

/-- The three perfect matchings of a 4-point coset: `B₀`, `B₁`, and `B₁ - B₀`. -/
noncomputable def cosetMatch (q : Fin 4 → Cube.Vertex 4) (m : Fin 3) :
    MvPolynomial (Cube.Vertex 4) K :=
  match m with
  | 0 => cosetBasis q 0
  | 1 => cosetBasis q 1
  | 2 => cosetBasis q 1 - cosetBasis q 0

/-- **3-matching non-collapse lemma**: for an irreducible `P` in `MemBracketSpan H` and any non-top
coset `r₀ ≠ 3`, writing `P = B₀^(r₀) Q₀ + B₁^(r₀) Q₁`, at least ONE of `Q₀`, `Q₁`, `Q₀ + Q₁` is
NOT divisible by any of the three matchings `cosetMatch (D.vtx 3) m` (`m ∈ Fin 3`) of the top coset. -/
theorem not_all_three_matchings_collapse {H : Finset (Cube.Vertex 4)}
    (D : CosetDecomp H) (c : (Fin 4 → Fin 2) → K)
    (hirr : Irreducible (bracketPoly D c)) {r₀ : Fin 4} (hr₀ : r₀ ≠ 3) :
    let Q₀ := sliceCoeff D c r₀ 0
    let Q₁ := sliceCoeff D c r₀ 1
    (∀ m : Fin 3, ¬ (cosetMatch (D.vtx 3) m ∣ Q₀)) ∨
    (∀ m : Fin 3, ¬ (cosetMatch (D.vtx 3) m ∣ Q₁)) ∨
    (∀ m : Fin 3, ¬ (cosetMatch (D.vtx 3) m ∣ (Q₀ + Q₁))) := by
  classical
  intro Q₀ Q₁
  by_contra h
  push Not at h
  obtain ⟨⟨m₀, S₀, hS₀⟩, ⟨m₁, S₁, hS₁⟩, ⟨m₂, S₂, hS₂⟩⟩ := h
  have hnot_m3 (m : Fin 3) : ¬ (cosetMatch (D.vtx 3) m ∣ bracketPoly D c) := by
    intro hm
    have hdvd_sub : ∃ a b : Cube.Vertex 4, a ≠ b ∧
        (X a - X b : MvPolynomial (Cube.Vertex 4) K) ∣ cosetMatch (D.vtx 3) m := by
      fin_cases m
      · exact ⟨D.vtx 3 0, D.vtx 3 1, D.vtx_ne_of_ne (by decide),
          ⟨X (D.vtx 3 2) - X (D.vtx 3 3), by simp [cosetMatch, cosetBasis]⟩⟩
      · exact ⟨D.vtx 3 0, D.vtx 3 2, D.vtx_ne_of_ne (by decide),
          ⟨X (D.vtx 3 1) - X (D.vtx 3 3), by simp [cosetMatch, cosetBasis]⟩⟩
      · exact ⟨D.vtx 3 0, D.vtx 3 3, D.vtx_ne_of_ne (by decide),
          ⟨X (D.vtx 3 1) - X (D.vtx 3 2), by simp [cosetMatch, cosetBasis]; ring⟩⟩
    obtain ⟨a, b, hab, hsub⟩ := hdvd_sub
    exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr hab (hsub.trans hm)
  have hPeq : bracketPoly D c = cosetBasis (D.vtx r₀) 0 * Q₀ + cosetBasis (D.vtx r₀) 1 * Q₁ :=
    bracketPoly_eq_slice D c r₀
  have hfree3 (G S : MvPolynomial (Cube.Vertex 4) K) (m : Fin 3)
      (hG_ma : ∀ v, G.degreeOf v ≤ 1) (hGS : G = cosetMatch (D.vtx 3) m * S) (s : Fin 4) :
      D.vtx 3 s ∉ S.vars := by
    by_cases hS0 : S = 0
    · simp [hS0]
    have hm_deg : (cosetMatch (K := K) (D.vtx 3) m).degreeOf (D.vtx 3 s) = 1 := by
      have hsub_ne (x y : Fin 4) (hxy : x ≠ y) :
          (X (D.vtx 3 x) - X (D.vtx 3 y) : MvPolynomial (Cube.Vertex 4) K) ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval (fun v ↦ if v = D.vtx 3 x then (1 : K) else 0)) h0
        simp [D.vtx_ne_of_ne (r₁ := 3) (s₁ := y) (r₂ := 3) (s₂ := x)
          (fun hp ↦ hxy (Prod.mk.inj hp).2.symm)] at this
      have hd_sub (x y : Fin 4) (hxy : x ≠ y) :
          (X (D.vtx 3 x) - X (D.vtx 3 y) : MvPolynomial (Cube.Vertex 4) K).degreeOf (D.vtx 3 s) =
            if s = x ∨ s = y then 1 else 0 := by
        have hle1 : (X (D.vtx 3 x) - X (D.vtx 3 y) : MvPolynomial (Cube.Vertex 4) K).degreeOf (D.vtx 3 s) ≤ 1 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · rw [degreeOf_X]; split_ifs <;> omega
          · rw [degreeOf_X]; split_ifs <;> omega
        by_cases hs : s = x ∨ s = y
        · simp only [hs, ↓reduceIte]
          apply le_antisymm hle1
          rcases hs with rfl | rfl
          · have hne : D.vtx 3 s ≠ D.vtx 3 y :=
              D.vtx_ne_of_ne (fun hp ↦ hxy (Prod.mk.inj hp).2)
            have h1 := degreeOf_add_le (D.vtx 3 s)
              (X (D.vtx 3 s) - X (D.vtx 3 y) : MvPolynomial (Cube.Vertex 4) K) (X (D.vtx 3 y))
            rw [sub_add_cancel, degreeOf_X_self, degreeOf_X_of_ne hne] at h1
            omega
          · have hne : D.vtx 3 s ≠ D.vtx 3 x :=
              D.vtx_ne_of_ne (fun hp ↦ hxy (Prod.mk.inj hp).2.symm)
            have h1 := degreeOf_sub_le (D.vtx 3 s) (X (D.vtx 3 x) : MvPolynomial (Cube.Vertex 4) K)
              (X (D.vtx 3 x) - X (D.vtx 3 s))
            rw [sub_sub_cancel, degreeOf_X_self, degreeOf_X_of_ne hne] at h1
            omega
        · simp only [hs, ↓reduceIte]
          push Not at hs
          have hnx : D.vtx 3 s ≠ D.vtx 3 x := D.vtx_ne_of_ne (fun hp ↦ hs.1 (Prod.mk.inj hp).2)
          have hny : D.vtx 3 s ≠ D.vtx 3 y := D.vtx_ne_of_ne (fun hp ↦ hs.2 (Prod.mk.inj hp).2)
          have h0 := degreeOf_sub_le (D.vtx 3 s) (X (D.vtx 3 x) : MvPolynomial (Cube.Vertex 4) K) (X (D.vtx 3 y))
          rw [degreeOf_X_of_ne hnx, degreeOf_X_of_ne hny] at h0
          omega
      fin_cases m
      · change (cosetBasis (K := K) (D.vtx 3) 0).degreeOf (D.vtx 3 s) = 1
        unfold cosetBasis
        rw [degreeOf_mul_eq (hsub_ne 0 1 (by decide)) (hsub_ne 2 3 (by decide)),
          hd_sub 0 1 (by decide), hd_sub 2 3 (by decide)]
        fin_cases s <;> decide
      · change (cosetBasis (K := K) (D.vtx 3) 1).degreeOf (D.vtx 3 s) = 1
        unfold cosetBasis
        rw [degreeOf_mul_eq (hsub_ne 0 2 (by decide)) (hsub_ne 1 3 (by decide)),
          hd_sub 0 2 (by decide), hd_sub 1 3 (by decide)]
        fin_cases s <;> decide
      · change (cosetBasis (K := K) (D.vtx 3) 1 - cosetBasis (K := K) (D.vtx 3) 0).degreeOf (D.vtx 3 s) = 1
        have heq : cosetBasis (K := K) (D.vtx 3) 1 - cosetBasis (K := K) (D.vtx 3) 0 =
            (X (D.vtx 3 0) - X (D.vtx 3 3)) * (X (D.vtx 3 1) - X (D.vtx 3 2)) := by
          unfold cosetBasis; ring
        rw [heq, degreeOf_mul_eq (hsub_ne 0 3 (by decide)) (hsub_ne 1 2 (by decide)),
          hd_sub 0 3 (by decide), hd_sub 1 2 (by decide)]
        fin_cases s <;> decide
    have hm_ne : cosetMatch (K := K) (D.vtx 3) m ≠ 0 := by
      intro h0; rw [h0, degreeOf_zero] at hm_deg; exact Nat.zero_ne_one hm_deg
    have hdeg := hG_ma (D.vtx 3 s)
    rw [hGS, degreeOf_mul_eq hm_ne hS0, hm_deg] at hdeg
    intro hv
    have hpos := (mem_vars_iff_degreeOf_ne_zero).mp hv
    omega
  have hQ0_ma : ∀ v, Q₀.degreeOf v ≤ 1 := degreeOf_sliceCoeff_le_one D c r₀ 0
  have hQ1_ma : ∀ v, Q₁.degreeOf v ≤ 1 := degreeOf_sliceCoeff_le_one D c r₀ 1
  have hQ01_ma : ∀ v, (Q₀ + Q₁).degreeOf v ≤ 1 := fun v ↦
    le_trans (degreeOf_add_le v Q₀ Q₁) (max_le (hQ0_ma v) (hQ1_ma v))
  have hS0_free : ∀ s, D.vtx 3 s ∉ S₀.vars := hfree3 Q₀ S₀ m₀ hQ0_ma hS₀
  have hS1_free : ∀ s, D.vtx 3 s ∉ S₁.vars := hfree3 Q₁ S₁ m₁ hQ1_ma hS₁
  have hS2_free : ∀ s, D.vtx 3 s ∉ S₂.vars := hfree3 (Q₀ + Q₁) S₂ m₂ hQ01_ma hS₂
  have hnot_factor (F S : MvPolynomial (Cube.Vertex 4) K)
      (hF_vars : ∀ v ∈ F.vars, D.cosetOf v = r₀ ∨ D.cosetOf v = 3)
      (hS_free : ∀ s, D.vtx 3 s ∉ S.vars) (hPFS : bracketPoly D c = F * S) : False := by
    have hF_nu : ¬ IsUnit F := by
      apply not_isUnit_of_mem_vars (v := D.vtx 3 0)
      have hv := mem_vars_of_memBracketSpan_ne_zero ⟨D, c, rfl⟩ hirr.ne_zero (D.vtx 3 0)
      rw [hPFS] at hv
      exact (Finset.mem_union.mp (vars_mul _ _ hv)).resolve_right (hS_free 0)
    have hS_nu : ¬ IsUnit S := by
      have hex_r : ∃ r₂ : Fin 4, r₂ ≠ r₀ ∧ r₂ ≠ 3 := by
        revert hr₀; fin_cases r₀ <;> decide
      obtain ⟨r₂, hr20, hr23⟩ := hex_r
      apply not_isUnit_of_mem_vars (v := D.vtx r₂ 0)
      have hv := mem_vars_of_memBracketSpan_ne_zero ⟨D, c, rfl⟩ hirr.ne_zero (D.vtx r₂ 0)
      rw [hPFS] at hv
      refine (Finset.mem_union.mp (vars_mul _ _ hv)).resolve_left fun hmem ↦ ?_
      have hc := hF_vars _ hmem
      rw [D.cosetOf_vtx] at hc
      exact hc.elim hr20 hr23
    exact (hirr.isUnit_or_isUnit hPFS).elim hF_nu hS_nu
  have hQ0_ne : Q₀ ≠ 0 := by
    intro h0
    exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr
      (D.vtx_ne_of_ne (r₁ := r₀) (s₁ := 0) (r₂ := r₀) (s₂ := 2)
        (fun hp ↦ (by decide : (0 : Fin 4) ≠ 2) (Prod.mk.inj hp).2))
      ⟨(X (D.vtx r₀ 1) - X (D.vtx r₀ 3)) * Q₁, by rw [hPeq, h0, mul_zero, zero_add, cosetBasis]; ring⟩
  have hQ1_ne : Q₁ ≠ 0 := by
    intro h0
    exact not_dvd_sub_of_irreducible ⟨D, c, rfl⟩ hirr
      (D.vtx_ne_of_ne (r₁ := r₀) (s₁ := 0) (r₂ := r₀) (s₂ := 1)
        (fun hp ↦ (by decide : (0 : Fin 4) ≠ 1) (Prod.mk.inj hp).2))
      ⟨(X (D.vtx r₀ 2) - X (D.vtx r₀ 3)) * Q₀, by rw [hPeq, h0, mul_zero, add_zero, cosetBasis]; ring⟩
  have hvars_BM (b : Fin 2) (m : Fin 3) (v : Cube.Vertex 4)
      (hv : v ∈ (cosetBasis (K := K) (D.vtx r₀) b * cosetMatch (D.vtx 3) m).vars) :
      D.cosetOf v = r₀ ∨ D.cosetOf v = 3 := by
    rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
    · left
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (vars_cosetBasis_subset (D.vtx r₀) b h1)
      exact D.cosetOf_vtx r₀ s
    · right
      have hsub : v ∈ Finset.univ.image (D.vtx 3) := by
        fin_cases m
        · exact vars_cosetBasis_subset (D.vtx 3) 0 h2
        · exact vars_cosetBasis_subset (D.vtx 3) 1 h2
        · simp only [cosetMatch] at h2
          rw [sub_eq_add_neg] at h2
          rcases Finset.mem_union.mp (vars_add_subset _ _ h2) with h2a | h2b
          · exact vars_cosetBasis_subset (D.vtx 3) 1 h2a
          · exact vars_cosetBasis_subset (D.vtx 3) 0 (by simpa using h2b)
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hsub
      exact D.cosetOf_vtx 3 s
  have hvars_lin (ε₀ ε₁ : K) (m₀' m₁' : Fin 3) (v : Cube.Vertex 4)
      (hv : v ∈ (C ε₀ * (cosetBasis (D.vtx r₀) 0 * cosetMatch (D.vtx 3) m₀') +
                 C ε₁ * (cosetBasis (D.vtx r₀) 1 * cosetMatch (D.vtx 3) m₁')).vars) :
      D.cosetOf v = r₀ ∨ D.cosetOf v = 3 := by
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
    · exact hvars_BM 0 m₀' v ((Finset.mem_union.mp (vars_mul _ _ h1)).resolve_left (by simp))
    · exact hvars_BM 1 m₁' v ((Finset.mem_union.mp (vars_mul _ _ h2)).resolve_left (by simp))
  have hfree_add {A B : MvPolynomial (Cube.Vertex 4) K}
      (hA : ∀ s, D.vtx 3 s ∉ A.vars) (hB : ∀ s, D.vtx 3 s ∉ B.vars) :
      ∀ s, D.vtx 3 s ∉ (A + B).vars := fun s hs ↦
    (Finset.mem_union.mp (vars_add_subset _ _ hs)).elim (hA s) (hB s)
  have hfree_sub {A B : MvPolynomial (Cube.Vertex 4) K}
      (hA : ∀ s, D.vtx 3 s ∉ A.vars) (hB : ∀ s, D.vtx 3 s ∉ B.vars) :
      ∀ s, D.vtx 3 s ∉ (A - B).vars := fun s hs ↦ by
    rw [sub_eq_add_neg] at hs
    exact (Finset.mem_union.mp (vars_add_subset _ _ hs)).elim (hA s) (fun h ↦ hB s (by simpa using h))
  have hfree_neg {A : MvPolynomial (Cube.Vertex 4) K} (hA : ∀ s, D.vtx 3 s ∉ A.vars) :
      ∀ s, D.vtx 3 s ∉ (-A).vars := fun s hs ↦ hA s (by simpa using hs)
  have hrel : cosetMatch (D.vtx 3) m₀ * S₀ + cosetMatch (D.vtx 3) m₁ * S₁ -
      cosetMatch (D.vtx 3) m₂ * S₂ = 0 := by
    rw [← hS₀, ← hS₁, ← hS₂]; ring
  have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases m₀ <;> fin_cases m₁ <;> fin_cases m₂ <;> dsimp only at * <;> simp only [hm0, hm1, hm2] at *
  · exact hnot_m3 0 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · exact hnot_m3 0 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · exact hnot_m3 0 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₀ - S₂) (Q₁ := S₁)
      (hfree_sub hS0_free hS2_free) hS1_free (by simp only [cosetMatch] at hrel; linear_combination hrel)
    exact hQ1_ne (by rw [hS₁, hlin.2, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₀) (Q₁ := S₁ - S₂)
      hS0_free (hfree_sub hS1_free hS2_free) (by simp only [cosetMatch] at hrel; linear_combination hrel)
    exact hQ0_ne (by rw [hS₀, hlin.1, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₀ + S₂) (Q₁ := S₁ - S₂)
      (hfree_add hS0_free hS2_free) (hfree_sub hS1_free hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = -S₂ := eq_neg_of_add_eq_zero_left hlin.1
    have h1 : S₁ = S₂ := sub_eq_zero.mp hlin.2
    exact hnot_factor _ S₂ (hvars_lin (-1) 1 0 1) hS2_free (by rw [hPeq, hS₀, hS₁, h0, h1]; simp; ring)
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₀ - S₁ - S₂) (Q₁ := S₁)
      (hfree_sub (hfree_sub hS0_free hS1_free) hS2_free) hS1_free
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    exact hQ1_ne (by rw [hS₁, hlin.2, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₀ - S₁) (Q₁ := S₁ - S₂)
      (hfree_sub hS0_free hS1_free) (hfree_sub hS1_free hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h1 : S₁ = S₂ := sub_eq_zero.mp hlin.2
    have h0 : S₀ = S₂ := (sub_eq_zero.mp hlin.1).trans h1
    exact hnot_factor _ S₂ (hvars_lin 1 1 0 2) hS2_free (by rw [hPeq, hS₀, hS₁, h0, h1]; simp; ring)
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₀ - S₁ + S₂) (Q₁ := S₁ - S₂)
      (hfree_add (hfree_sub hS0_free hS1_free) hS2_free) (hfree_sub hS1_free hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = 0 := by linear_combination hlin.1 + hlin.2
    exact hQ0_ne (by rw [hS₀, h0, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₁ - S₂) (Q₁ := S₀)
      (hfree_sub hS1_free hS2_free) hS0_free (by simp only [cosetMatch] at hrel; linear_combination hrel)
    exact hQ0_ne (by rw [hS₀, hlin.2, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₁) (Q₁ := S₀ - S₂)
      hS1_free (hfree_sub hS0_free hS2_free) (by simp only [cosetMatch] at hrel; linear_combination hrel)
    exact hQ1_ne (by rw [hS₁, hlin.1, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := S₁ + S₂) (Q₁ := S₀ - S₂)
      (hfree_add hS1_free hS2_free) (hfree_sub hS0_free hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = S₂ := sub_eq_zero.mp hlin.2
    have h1 : S₁ = -S₂ := eq_neg_of_add_eq_zero_left hlin.1
    exact hnot_factor _ S₂ (hvars_lin 1 (-1) 1 0) hS2_free (by rw [hPeq, hS₀, hS₁, h0, h1]; simp; ring)
  · exact hnot_m3 1 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · exact hnot_m3 1 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · exact hnot_m3 1 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₁ - S₂) (Q₁ := S₀ + S₁)
      (hfree_sub (hfree_neg hS1_free) hS2_free) (hfree_add hS0_free hS1_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h1 : S₁ = -S₂ := by linear_combination -hlin.1
    have h0 : S₀ = S₂ := by linear_combination hlin.2 - h1
    exact hnot_factor _ S₂ (hvars_lin 1 (-1) 1 2) hS2_free (by rw [hPeq, hS₀, hS₁, h0, h1]; simp; ring)
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₁) (Q₁ := S₀ + S₁ - S₂)
      (hfree_neg hS1_free) (hfree_sub (hfree_add hS0_free hS1_free) hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h1 : S₁ = 0 := neg_eq_zero.mp hlin.1
    exact hQ1_ne (by rw [hS₁, h1, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₁ + S₂) (Q₁ := S₀ + S₁ - S₂)
      (hfree_add (hfree_neg hS1_free) hS2_free) (hfree_sub (hfree_add hS0_free hS1_free) hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = 0 := by linear_combination hlin.1 + hlin.2
    exact hQ0_ne (by rw [hS₀, h0, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₀ + S₁ - S₂) (Q₁ := S₀)
      (hfree_sub (hfree_add (hfree_neg hS0_free) hS1_free) hS2_free) hS0_free
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    exact hQ0_ne (by rw [hS₀, hlin.2, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₀ + S₁) (Q₁ := S₀ - S₂)
      (hfree_add (hfree_neg hS0_free) hS1_free) (hfree_sub hS0_free hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = S₂ := sub_eq_zero.mp hlin.2
    have h1 : S₁ = S₂ := by linear_combination hlin.1 + h0
    exact hnot_factor _ S₂ (hvars_lin 1 1 2 0) hS2_free (by rw [hPeq, hS₀, hS₁, h0, h1]; simp; ring)
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₀ + S₁ + S₂) (Q₁ := S₀ - S₂)
      (hfree_add (hfree_add (hfree_neg hS0_free) hS1_free) hS2_free) (hfree_sub hS0_free hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h1 : S₁ = 0 := by linear_combination hlin.1 + hlin.2
    exact hQ1_ne (by rw [hS₁, h1, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₀ - S₂) (Q₁ := S₀ + S₁)
      (hfree_sub (hfree_neg hS0_free) hS2_free) (hfree_add hS0_free hS1_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = -S₂ := by linear_combination -hlin.1
    have h1 : S₁ = S₂ := by linear_combination hlin.2 - h0
    exact hnot_factor _ S₂ (hvars_lin (-1) 1 2 1) hS2_free (by rw [hPeq, hS₀, hS₁, h0, h1]; simp; ring)
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₀) (Q₁ := S₀ + S₁ - S₂)
      (hfree_neg hS0_free) (hfree_sub (hfree_add hS0_free hS1_free) hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h0 : S₀ = 0 := neg_eq_zero.mp hlin.1
    exact hQ0_ne (by rw [hS₀, h0, mul_zero])
  · have hlin := slice_eq_zero_of_eq D (r₀ := 3) (Q₀ := -S₀ + S₂) (Q₁ := S₀ + S₁ - S₂)
      (hfree_add (hfree_neg hS0_free) hS2_free) (hfree_sub (hfree_add hS0_free hS1_free) hS2_free)
      (by simp only [cosetMatch] at hrel; linear_combination hrel)
    have h1 : S₁ = 0 := by linear_combination hlin.1 + hlin.2
    exact hQ1_ne (by rw [hS₁, h1, mul_zero])
  · exact hnot_m3 2 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · exact hnot_m3 2 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩
  · exact hnot_m3 2 ⟨cosetBasis (D.vtx r₀) 0 * S₀ + cosetBasis (D.vtx r₀) 1 * S₁, by rw [hPeq, hS₀, hS₁]; ring⟩

/-- If `Q = B₀^(3) * R₀ + B₁^(3) * R₁` (with `R₀, R₁` free of coset 3) is NOT divisible by any of
the three matchings `cosetMatch (D.vtx 3) m`, then for every non-top vertex `D.vtx 3 s` (`s ≠ 3`)
of the top coset, `solveDet4 (polyFn Q) (D.vtx 3 s)` is nonzero at some point! -/
theorem exists_solveDet4_ne_zero_of_not_dvd_cosetMatch [Infinite K]
    {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    {Q R₀ R₁ : MvPolynomial (Cube.Vertex 4) K}
    (hQeq : Q = cosetBasis (D.vtx 3) 0 * R₀ + cosetBasis (D.vtx 3) 1 * R₁)
    (hR₀ : ∀ s, D.vtx 3 s ∉ R₀.vars) (hR₁ : ∀ s, D.vtx 3 s ∉ R₁.vars)
    (hnot : ∀ m : Fin 3, ¬ (cosetMatch (D.vtx 3) m ∣ Q))
    {s : Fin 4} (hs : s ≠ 3) :
    ∃ f : Cube.Vertex 4 → K, solveDet4 (polyFn Q) (D.vtx 3 s) f ≠ 0 := by
  have hR₀_ne : R₀ ≠ 0 := fun h0 ↦
    hnot 1 ⟨R₁, by rw [hQeq, h0, mul_zero, zero_add, cosetMatch]⟩
  have hR₁_ne : R₁ ≠ 0 := fun h0 ↦
    hnot 0 ⟨R₀, by rw [hQeq, h0, mul_zero, add_zero, cosetMatch]⟩
  have hR₀₁_ne : R₀ + R₁ ≠ 0 := fun h0 ↦ by
    have h1 : R₁ = -R₀ := eq_neg_of_add_eq_zero_right h0
    exact hnot 2 ⟨-R₀, by rw [hQeq, h1, cosetMatch]; ring⟩
  have hprod_ne : R₀ * R₁ * (R₀ + R₁) ≠ 0 := mul_ne_zero (mul_ne_zero hR₀_ne hR₁_ne) hR₀₁_ne
  obtain ⟨f₀, hf₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  simp only [map_mul, map_add] at hf₀
  have hr0 : MvPolynomial.eval f₀ R₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hf₀)
  have hr1 : MvPolynomial.eval f₀ R₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hf₀)
  have hr01 : MvPolynomial.eval f₀ R₀ + MvPolynomial.eval f₀ R₁ ≠ 0 := right_ne_zero_of_mul hf₀
  have hev_free (G : MvPolynomial (Cube.Vertex 4) K) (hG : ∀ t, D.vtx 3 t ∉ G.vars)
      (a₀ a₁ a₂ a₃ : K) :
      MvPolynomial.eval
        (update (update (update (update f₀ (D.vtx 3 0) a₀) (D.vtx 3 1) a₁) (D.vtx 3 2) a₂)
          (D.vtx 3 3) a₃) G = MvPolynomial.eval f₀ G := by
    rw [CubeType.eval_update_of_notMem_vars (hG 3),
      CubeType.eval_update_of_notMem_vars (hG 2),
      CubeType.eval_update_of_notMem_vars (hG 1),
      CubeType.eval_update_of_notMem_vars (hG 0)]
  have hne : ∀ i j : Fin 4, i ≠ j → D.vtx 3 i ≠ D.vtx 3 j := fun i j hij ↦
    D.vtx_ne_of_ne (fun hp ↦ hij (Prod.mk.inj hp).2)
  have hevQ (a₀ a₁ a₂ a₃ : K) :
      polyFn Q (update (update (update (update f₀ (D.vtx 3 0) a₀) (D.vtx 3 1) a₁) (D.vtx 3 2) a₂)
        (D.vtx 3 3) a₃) =
      (a₀ - a₁) * (a₂ - a₃) * MvPolynomial.eval f₀ R₀ +
      (a₀ - a₂) * (a₁ - a₃) * MvPolynomial.eval f₀ R₁ := by
    unfold polyFn
    rw [hQeq, map_add, map_mul, map_mul, eval_cosetBasis, eval_cosetBasis,
      hev_free R₀ hR₀, hev_free R₁ hR₁]
    simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide)]
  fin_cases s
  · refine ⟨update (update f₀ (D.vtx 3 1) 0) (D.vtx 3 2) 1, ?_⟩
    change solveDet4 (polyFn Q) (D.vtx 3 0) _ ≠ 0
    have hupd (a b : K) :
        update (update (update (update f₀ (D.vtx 3 1) 0) (D.vtx 3 2) 1) top4V a) (D.vtx 3 0) b =
        update (update (update (update f₀ (D.vtx 3 0) b) (D.vtx 3 1) 0) (D.vtx 3 2) 1) (D.vtx 3 3) a := by
      rw [← D.top_eq]
      funext v
      by_cases h3 : v = D.vtx 3 3
      · subst h3; simp [hne 3 0 (by decide)]
      · by_cases h2 : v = D.vtx 3 2
        · subst h2; simp [hne 2 0 (by decide), hne 2 3 (by decide)]
        · by_cases h1 : v = D.vtx 3 1
          · subst h1; simp [hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)]
          · by_cases h0 : v = D.vtx 3 0
            · subst h0; simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]
            · simp [h0, h1, h2, h3]
    unfold solveDet4
    simp only [hupd, hevQ]
    intro h0
    exact mul_ne_zero hr0 hr1 (by linear_combination -h0)
  · refine ⟨update (update f₀ (D.vtx 3 0) 0) (D.vtx 3 2) 1, ?_⟩
    change solveDet4 (polyFn Q) (D.vtx 3 1) _ ≠ 0
    have hupd (a b : K) :
        update (update (update (update f₀ (D.vtx 3 0) 0) (D.vtx 3 2) 1) top4V a) (D.vtx 3 1) b =
        update (update (update (update f₀ (D.vtx 3 0) 0) (D.vtx 3 1) b) (D.vtx 3 2) 1) (D.vtx 3 3) a := by
      rw [← D.top_eq]
      funext v
      by_cases h3 : v = D.vtx 3 3
      · subst h3; simp [hne 3 1 (by decide)]
      · by_cases h2 : v = D.vtx 3 2
        · subst h2; simp [hne 2 1 (by decide), hne 2 3 (by decide)]
        · by_cases h1 : v = D.vtx 3 1
          · subst h1; simp [hne 1 2 (by decide), hne 1 3 (by decide)]
          · by_cases h0 : v = D.vtx 3 0
            · subst h0; simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]
            · simp [h0, h1, h2, h3]
    unfold solveDet4
    simp only [hupd, hevQ]
    intro h0
    exact mul_ne_zero hr1 hr01 (by linear_combination h0)
  · refine ⟨update (update f₀ (D.vtx 3 0) 0) (D.vtx 3 1) 1, ?_⟩
    change solveDet4 (polyFn Q) (D.vtx 3 2) _ ≠ 0
    have hupd (a b : K) :
        update (update (update (update f₀ (D.vtx 3 0) 0) (D.vtx 3 1) 1) top4V a) (D.vtx 3 2) b =
        update (update (update (update f₀ (D.vtx 3 0) 0) (D.vtx 3 1) 1) (D.vtx 3 2) b) (D.vtx 3 3) a := by
      rw [← D.top_eq]
      funext v
      by_cases h3 : v = D.vtx 3 3
      · subst h3; simp [hne 3 2 (by decide)]
      · by_cases h2 : v = D.vtx 3 2
        · subst h2; simp [hne 2 3 (by decide)]
        · by_cases h1 : v = D.vtx 3 1
          · subst h1; simp [hne 1 2 (by decide), hne 1 3 (by decide)]
          · by_cases h0 : v = D.vtx 3 0
            · subst h0; simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]
            · simp [h0, h1, h2, h3]
    unfold solveDet4
    simp only [hupd, hevQ]
    intro h0
    exact mul_ne_zero hr0 hr01 (by linear_combination h0)
  · exact absurd rfl hs

end BracketSpan

end IntegrableSystems.BHCC.ConjectureA
