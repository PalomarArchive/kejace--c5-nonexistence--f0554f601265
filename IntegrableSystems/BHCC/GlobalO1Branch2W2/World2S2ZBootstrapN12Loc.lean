/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapChartRegular
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapHeight

/-!
# Localized source/target equivalence and anchor unit for the alternative N12 chart

This module constructs:
1. A reusable `IsLocalization` composition theorem for iterated `Localization.Away` towers
   over a UFD (`isLocalization_sup_powers_away`), preserving `IsRelPrime` at arbitrary depth.
2. The 3-step `Localization.Away` target tower `ChartRing K → N12Target1 Q → N12Target2 Q → TargetN12Local Q`
   and the full source localization `InitN12Local Q` (retaining ALL five lower slopes including face 1,
   together with all four private discriminants).
3. The exact algebra equivalence `n12ChartEquiv : InitN12Local Q ≃ₐ[K] TargetN12Local Q`.
4. The alternative-anchor unit theorem `n12_anchor_unit_one`: `eval (baseInit x) (G 1) ≠ 0`
   whenever `eval x (allDegA Q) ≠ 0`, `normC Q x 1 ≠ 0`, and `normG Q x 1 ≠ 0` (with NO assumption on `g0`).
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal UnitLinks
open Function hiding eval
variable {K : Type*} [Field K]

section AwayHelpers

/-- Lift a `K`-algebra hom across any `[IsLocalization.Away d S]` when `f d` is a unit. -/
def awayLiftAlgHom {R S B : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [CommRing B] [Algebra K B]
    (d : R) [IsLocalization.Away d S] (f : R →ₐ[K] B) (hd : IsUnit (f d)) : S →ₐ[K] B :=
  IsLocalization.liftAlgHom (M := Submonoid.powers d) (S := S) (f := f) fun y ↦ by
    obtain ⟨k, hk⟩ := y.property
    dsimp only at hk
    rw [← hk, map_pow]
    exact hd.pow k

@[simp] theorem awayLiftAlgHom_algebraMap {R S B : Type*} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [CommRing B] [Algebra K B]
    (d : R) [IsLocalization.Away d S] (f : R →ₐ[K] B) (hd : IsUnit (f d)) (r : R) :
    awayLiftAlgHom (S := S) d f hd (algebraMap R S r) = f r :=
  IsLocalization.lift_eq _ r

theorem awayAlgHom_ext {R S B : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [CommRing B] [Algebra K B]
    (d : R) [IsLocalization.Away d S] (g₁ g₂ : S →ₐ[K] B)
    (h : ∀ r : R, g₁ (algebraMap R S r) = g₂ (algebraMap R S r)) : g₁ = g₂ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext r
  exact h r

/-- Any ring homomorphism preserves `regularInv`. -/
theorem map_regularInv_hom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {a : R} (h : IsUnit a) :
    f (regularInv h) = regularInv (h.map f) := by
  symm
  apply regularInv_eq (h.map f)
  rw [← map_mul, mul_regularInv, map_one]

/-- Any ring homomorphism preserves `regularPivot`. -/
theorem map_regularPivot_hom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c d z : R) (hz : IsUnit (a * z + b)) :
    f (regularPivot a b c d z hz) =
      regularPivot (f a) (f b) (f c) (f d) (f z) (by
        simpa only [map_add, map_mul] using hz.map f) := by
  unfold regularPivot
  rw [map_mul, map_neg, map_add, map_mul, map_regularInv_hom]
  congr 1
  apply regularInv_eq
  calc
    f (a * z + b) * regularInv (by simpa only [map_add, map_mul] using hz.map f)
        = (f a * f z + f b) * regularInv (by simpa only [map_add, map_mul] using hz.map f) :=
          congrArg (· * _) (by rw [map_add, map_mul])
    _ = 1 := mul_regularInv _

/-- An iterated `Localization.Away` step over an existing localization `IsLocalization M S`
is again a localization of the base ring `R` at `M ⊔ Submonoid.powers r`, where
`x * algebraMap R S m = algebraMap R S r`. -/
theorem isLocalization_sup_powers_away {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (M : Submonoid R) [IsLocalization M S] (x : S) [IsLocalization.Away x T]
    {r : R} {m : M} (hrm : x * algebraMap R S m.val = algebraMap R S r) :
    IsLocalization (M ⊔ Submonoid.powers r) T := by
  have hmap_r : algebraMap R T r = algebraMap S T x * algebraMap R T m.val := by
    rw [IsScalarTower.algebraMap_apply R S T r, ← hrm, map_mul,
      ← IsScalarTower.algebraMap_apply R S T m.val]
  have hunit_x : IsUnit (algebraMap S T x) := IsLocalization.Away.algebraMap_isUnit x
  have hunit_m : ∀ y ∈ M, IsUnit (algebraMap R T y) := fun y hy ↦ by
    rw [IsScalarTower.algebraMap_apply R S T y]
    exact (IsLocalization.map_units S ⟨y, hy⟩).map (algebraMap S T)
  have hunit_r : IsUnit (algebraMap R T r) := by
    rw [hmap_r]
    exact hunit_x.mul (hunit_m m.val m.property)
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨y, hy⟩
    rw [Submonoid.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, ⟨k, rfl⟩, rfl⟩ := hy
    rw [map_mul, map_pow]
    exact (hunit_m y₁ hy₁).mul (hunit_r.pow k)
  · intro t
    obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hst⟩ := IsLocalization.surj (Submonoid.powers x) t
    obtain ⟨⟨a, m'⟩, hsm⟩ := IsLocalization.surj M s
    have hmem : m'.val * r ^ k ∈ M ⊔ Submonoid.powers r :=
      Submonoid.mul_mem _ (Submonoid.mem_sup_left m'.property)
        (Submonoid.mem_sup_right ⟨k, rfl⟩)
    refine ⟨⟨a * m.val ^ k, ⟨m'.val * r ^ k, hmem⟩⟩, ?_⟩
    dsimp only
    calc
      t * algebraMap R T (m'.val * r ^ k)
          = t * (algebraMap S T x ^ k * algebraMap R T (m.val ^ k) * algebraMap R T m'.val) := by
            rw [map_mul, map_pow, hmap_r, mul_pow, map_pow]; ring
      _ = (t * algebraMap S T (x ^ k)) * algebraMap R T m'.val * algebraMap R T (m.val ^ k) := by
            rw [map_pow (algebraMap S T) x k]; ring
      _ = algebraMap S T (s * algebraMap R S m'.val) * algebraMap R T (m.val ^ k) := by
            rw [hst, IsScalarTower.algebraMap_apply R S T m'.val, map_mul]
      _ = algebraMap R T (a * m.val ^ k) := by
            rw [hsm, ← IsScalarTower.algebraMap_apply R S T a, map_mul]
  · intro a b hab
    rw [IsScalarTower.algebraMap_apply R S T a, IsScalarTower.algebraMap_apply R S T b] at hab
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers x) hab
    have hmul : algebraMap R S (r ^ k * a) = algebraMap R S (r ^ k * b) := by
      have hrk : algebraMap R S (r ^ k) = x ^ k * algebraMap R S (m.val ^ k) := by
        rw [map_pow, ← hrm, mul_pow, map_pow]
      rw [map_mul, map_mul, hrk]
      calc
        x ^ k * algebraMap R S (m.val ^ k) * algebraMap R S a
            = algebraMap R S (m.val ^ k) * (x ^ k * algebraMap R S a) := by ring
        _ = algebraMap R S (m.val ^ k) * (x ^ k * algebraMap R S b) := by rw [hk]
        _ = x ^ k * algebraMap R S (m.val ^ k) * algebraMap R S b := by ring
    obtain ⟨m', hm'⟩ := IsLocalization.exists_of_eq (M := M) hmul
    refine ⟨⟨m'.val * r ^ k, Submonoid.mul_mem _ (Submonoid.mem_sup_left m'.property)
      (Submonoid.mem_sup_right ⟨k, rfl⟩)⟩, ?_⟩
    dsimp only
    linear_combination hm'

/-- Localization away preserves `IsDomain` when the inverted element is nonzero. -/
theorem isDomain_away {R : Type*} [CommRing R] [IsDomain R] {d : R} (hd : d ≠ 0) :
    IsDomain (Localization.Away d) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)

end AwayHelpers

section N12LocalChart

variable [Infinite K]

omit [Infinite K] in
/-- Functoriality of `n12PencilOver` under any `K`-algebra hom. -/
theorem map_n12PencilOver {R S : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → R)
    (u0 : R) (q : Fin 4) :
    f (n12PencilOver Q w u0 q).a = (n12PencilOver Q (f ∘ w) (f u0) q).a ∧
    f (n12PencilOver Q w u0 q).b = (n12PencilOver Q (f ∘ w) (f u0) q).b ∧
    f (n12PencilOver Q w u0 q).c = (n12PencilOver Q (f ∘ w) (f u0) q).c ∧
    f (n12PencilOver Q w u0 q).d = (n12PencilOver Q (f ∘ w) (f u0) q).d := by
  have hbase : f ∘ n12Base w u0 q = n12Base (f ∘ w) (f u0) q := by
    funext v
    simp only [comp_apply, n12Base, n12Lower]
    cases hi : v5InitIdx (Fin.insertNth (n12Companion q) false v) with
    | none => simp
    | some col =>
      simp only [Option.elim_some, n12Fill]
      cases n12Index col with
      | inl r => rfl
      | inr i =>
        cases i with
        | inl j => fin_cases j <;> (split_ifs <;> simp)
        | inr r => rfl
  have hev (P : MvPolynomial (Vertex 4) K) :
      f (eval₂ (algebraMap K R) (n12Base w u0 q) P) =
        eval₂ (algebraMap K S) (n12Base (f ∘ w) (f u0) q) P := by
    change (f.comp ((aeval (R := K)) (n12Base w u0 q))) P =
      (aeval (R := K)) (n12Base (f ∘ w) (f u0) q) P
    rw [comp_aeval]
    exact congrArg (fun g ↦ (aeval (R := K)) g P) hbase
  exact ⟨hev _, hev _, hev _, hev _⟩

omit [Infinite K] in
/-- Specialization of `n12PencilOver` to `K` agrees with `n12Pencil`. -/
theorem n12PencilOver_field (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → K)
    (u0 : K) (q : Fin 4) :
    n12PencilOver Q w u0 q = n12Pencil Q w u0 q := by
  cases h : n12PencilOver Q w u0 q
  cases h' : n12Pencil Q w u0 q
  simp only [n12PencilOver, n12Pencil, Algebra.algebraMap_self, eval₂_id] at h h'
  rw [← h, ← h']

/-- The four private discriminants pulled back to the initial polynomial ring `InitRing K`. -/
def n12InitPrivateDisc (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) : InitRing K :=
  aeval (lowerVec4 (0 : InitRing K) (n12Companion q))
    (privateDisc Q (n12PrivateSlot q) top4V)

omit [Infinite K] in
/-- Evaluating `n12InitPrivateDisc` at an initial tuple agrees with the companion lower profile. -/
theorem eval_n12InitPrivateDisc (Q : MvPolynomial (Vertex 4) K) (q : Fin 4)
    (y : InitialData 4 K) :
    eval y (n12InitPrivateDisc Q q) =
      eval (lower4 y (n12Companion q)) (privateDisc Q (n12PrivateSlot q) top4V) := by
  rw [n12InitPrivateDisc, RegCascade.eval_aeval_rc]
  apply congrArg (fun z : Vertex 4 → K ↦ eval z (privateDisc Q (n12PrivateSlot q) top4V))
  funext v
  unfold lowerVec4 lower4 ext0
  split_ifs <;> simp

/-- Ring-valued pullback of `n12InitPrivateDisc` equals the pencil determinant. -/
theorem n12_pull_privateDisc {R : Type*} [CommRing R] [Algebra K R]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) (q : Fin 4) :
    n12Pull w u (n12InitPrivateDisc Q q) =
      (n12PencilOver Q w (u 0) q).b * (n12PencilOver Q w (u 0) q).c -
        (n12PencilOver Q w (u 0) q).a * (n12PencilOver Q w (u 0) q).d := by
  rw [n12InitPrivateDisc]
  change n12Pull w u (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  simp only [n12_pull_lowerVec]
  rw [n12_lower_fill]
  have he := eval₂_eq_of_degreeOf_zero_bt (algebraMap K R)
    (privateDisc_degree_private hMA (n12_private_slot_ne_top q))
    (f := update (n12Base w (u 0) q) (n12PrivateSlot q) (u q))
    (g := n12Base w (u 0) q) (fun v hv ↦ update_of_ne hv _ _)
  rw [he, privateDisc_eq_free (hMA top4V) (n12_private_slot_ne_top q)]
  simp only [eval₂_sub, eval₂_mul, n12PencilOver]
  ring

/-- Source denominator for the full N12 chart: ALL five lower slopes (including face 1!) and
all four private discriminants. -/
def n12InitDen (Q : MvPolynomial (Vertex 4) K) : InitRing K :=
  (∏ m : Fin 5, lowerA4 (polyFn Q) m) * (∏ q : Fin 4, n12InitPrivateDisc Q q)

/-- Full source local ring for the N12 chart. -/
abbrev InitN12Local (Q : MvPolynomial (Vertex 4) K) :=
  Localization.Away (n12InitDen Q)

omit [Infinite K] in
/-- Every lower slope `m : Fin 5` (including face 1) is a unit in `InitN12Local Q`. -/
theorem n12Init_slope_isUnit (Q : MvPolynomial (Vertex 4) K) (m : Fin 5) :
    IsUnit (algebraMap (InitRing K) (InitN12Local Q) (lowerA4 (polyFn Q) m)) :=
  IsLocalization.Away.isUnit_of_dvd (n12InitDen Q)
    ((Finset.dvd_prod_of_mem (fun m ↦ lowerA4 (polyFn Q) m) (Finset.mem_univ m)).trans
      (dvd_mul_right _ _))

omit [Infinite K] in
/-- Every private discriminant `q : Fin 4` is a unit in `InitN12Local Q`. -/
theorem n12Init_disc_isUnit (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    IsUnit (algebraMap (InitRing K) (InitN12Local Q) (n12InitPrivateDisc Q q)) :=
  IsLocalization.Away.isUnit_of_dvd (n12InitDen Q)
    ((Finset.dvd_prod_of_mem (n12InitPrivateDisc Q) (Finset.mem_univ q)).trans
      (dvd_mul_left _ _))

/-- The source denominator is nonzero at the layered point whenever `A, c1, g1 ≠ 0`
(no assumption on `g0`). -/
theorem eval_n12InitDen_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) :
    eval (baseInit x) (n12InitDen Q) ≠ 0 := by
  rw [n12InitDen, map_mul, map_prod, map_prod]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro m _
    rw [eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x m).1]
    exact hA
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    rw [eval_n12InitPrivateDisc, ← n12_lower_source,
      n12_layered_discriminant hMA hΔ hα hA]
    apply mul_ne_zero _ (pow_ne_zero 2 hA)
    apply neg_ne_zero.mpr
    split_ifs <;> assumption

/-- Point specialization on `InitN12Local Q`. -/
def n12InitAtPoint (Q : MvPolynomial (Vertex 4) K) (y : InitialData 4 K)
    (hy : eval y (n12InitDen Q) ≠ 0) : InitN12Local Q →ₐ[K] K :=
  awayLiftAlgHom (n12InitDen Q) (aeval y) (isUnit_iff_ne_zero.mpr hy)

omit [Infinite K] in
@[simp] theorem n12InitAtPoint_algebraMap (Q : MvPolynomial (Vertex 4) K) (y : InitialData 4 K)
    (hy : eval y (n12InitDen Q) ≠ 0) (P : InitRing K) :
    n12InitAtPoint Q y hy (algebraMap _ _ P) = eval y P := by
  simp [n12InitAtPoint]

/-! ### 3-Step Target Localization Tower over `ChartRing K` -/

/-- The 11 direct + 11 fibre variables inside `ChartRing K`. -/
def n12ChartW : (Fin 11 ⊕ Fin 11) → ChartRing K
  | .inl r => X (.inl ⟨r.val, by omega⟩)
  | .inr r => X (.inr r)

/-- The 4 target lag variables inside `ChartRing K`. -/
def n12ChartZ : Fin 4 → ChartRing K :=
  fun q ↦ X (.inl ⟨q.val + 11, by omega⟩)

/-- Step 1 target denominator: first backward solve denominator and first discriminant. -/
def n12TargetDen0 (Q : MvPolynomial (Vertex 4) K) : ChartRing K :=
  ((n12PencilOver Q n12ChartW 0 0).a * n12ChartZ 0 + (n12PencilOver Q n12ChartW 0 0).b) *
    ((n12PencilOver Q n12ChartW 0 0).b * (n12PencilOver Q n12ChartW 0 0).c -
      (n12PencilOver Q n12ChartW 0 0).a * (n12PencilOver Q n12ChartW 0 0).d)

/-- First stage of the N12 target localization tower. -/
abbrev N12Target1 (Q : MvPolynomial (Vertex 4) K) :=
  Localization.Away (n12TargetDen0 Q)

def n12Target1W (Q : MvPolynomial (Vertex 4) K) : (Fin 11 ⊕ Fin 11) → N12Target1 Q :=
  fun i ↦ algebraMap (ChartRing K) (N12Target1 Q) (n12ChartW i)

def n12Target1Z (Q : MvPolynomial (Vertex 4) K) : Fin 4 → N12Target1 Q :=
  fun q ↦ algebraMap (ChartRing K) (N12Target1 Q) (n12ChartZ q)

omit [Infinite K] in
theorem n12Target1_den0_isUnit (Q : MvPolynomial (Vertex 4) K) :
    IsUnit ((n12PencilOver Q (n12Target1W Q) 0 0).a * n12Target1Z Q 0 +
      (n12PencilOver Q (n12Target1W Q) 0 0).b) := by
  have hm := map_n12PencilOver (IsScalarTower.toAlgHom K (ChartRing K) (N12Target1 Q))
    Q n12ChartW 0 0
  have hW : ⇑(IsScalarTower.toAlgHom K (ChartRing K) (N12Target1 Q)) ∘ n12ChartW =
      n12Target1W Q := rfl
  rw [hW, map_zero] at hm
  have hmap : algebraMap (ChartRing K) (N12Target1 Q)
      ((n12PencilOver Q n12ChartW 0 0).a * n12ChartZ 0 + (n12PencilOver Q n12ChartW 0 0).b) =
      (n12PencilOver Q (n12Target1W Q) 0 0).a * n12Target1Z Q 0 +
        (n12PencilOver Q (n12Target1W Q) 0 0).b := by
    simp only [map_add, map_mul]
    exact congrArg₂ (· + ·) (congrArg (· * n12Target1Z Q 0) hm.1) hm.2.1
  rw [← hmap]
  exact IsLocalization.Away.isUnit_of_dvd (n12TargetDen0 Q) (dvd_mul_right _ _)

/-- First solved private variable `u₀ = y₂` inside `N12Target1 Q`. -/
def n12Target1U0 (Q : MvPolynomial (Vertex 4) K) : N12Target1 Q :=
  n12RegularFirst Q (n12Target1W Q) (n12Target1Z Q) (n12Target1_den0_isUnit Q)

/-- All four backward denominators inside `N12Target1 Q`, retaining `u₀`. -/
def n12TargetSolveDen (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) : N12Target1 Q :=
  (n12PencilOver Q (n12Target1W Q) (n12Target1U0 Q) q).a * n12Target1Z Q q +
    (n12PencilOver Q (n12Target1W Q) (n12Target1U0 Q) q).b

/-- All four private discriminants inside `N12Target1 Q`, retaining `u₀`. -/
def n12TargetSolveDet (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) : N12Target1 Q :=
  (n12PencilOver Q (n12Target1W Q) (n12Target1U0 Q) q).b *
      (n12PencilOver Q (n12Target1W Q) (n12Target1U0 Q) q).c -
    (n12PencilOver Q (n12Target1W Q) (n12Target1U0 Q) q).a *
      (n12PencilOver Q (n12Target1W Q) (n12Target1U0 Q) q).d

/-- Step 2 target denominator in `N12Target1 Q`. -/
def n12TargetDen2 (Q : MvPolynomial (Vertex 4) K) : N12Target1 Q :=
  (∏ q : Fin 4, n12TargetSolveDen Q q) * (∏ q : Fin 4, n12TargetSolveDet Q q)

/-- Second stage of the N12 target localization tower (all 4 private solves live here). -/
abbrev N12Target2 (Q : MvPolynomial (Vertex 4) K) :=
  Localization.Away (n12TargetDen2 Q)

def n12Target2W (Q : MvPolynomial (Vertex 4) K) : (Fin 11 ⊕ Fin 11) → N12Target2 Q :=
  fun i ↦ algebraMap (N12Target1 Q) (N12Target2 Q) (n12Target1W Q i)

def n12Target2Z (Q : MvPolynomial (Vertex 4) K) : Fin 4 → N12Target2 Q :=
  fun q ↦ algebraMap (N12Target1 Q) (N12Target2 Q) (n12Target1Z Q q)

theorem n12Target2_den0_isUnit (Q : MvPolynomial (Vertex 4) K) :
    IsUnit ((n12PencilOver Q (n12Target2W Q) 0 0).a * n12Target2Z Q 0 +
      (n12PencilOver Q (n12Target2W Q) 0 0).b) := by
  have hm := map_n12PencilOver (IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q))
    Q (n12Target1W Q) 0 0
  have hW : ⇑(IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q)) ∘ n12Target1W Q =
      n12Target2W Q := rfl
  rw [hW, map_zero] at hm
  have he : algebraMap (N12Target1 Q) (N12Target2 Q)
      ((n12PencilOver Q (n12Target1W Q) 0 0).a * n12Target1Z Q 0 +
        (n12PencilOver Q (n12Target1W Q) 0 0).b) =
      (n12PencilOver Q (n12Target2W Q) 0 0).a * n12Target2Z Q 0 +
        (n12PencilOver Q (n12Target2W Q) 0 0).b := by
    simp only [map_add, map_mul]
    exact congrArg₂ (· + ·) (congrArg (· * n12Target2Z Q 0) hm.1) hm.2.1
  rw [← he]
  exact (n12Target1_den0_isUnit Q).map (algebraMap (N12Target1 Q) (N12Target2 Q))

theorem n12Target2_u0_eq (Q : MvPolynomial (Vertex 4) K) :
    n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q) =
      algebraMap (N12Target1 Q) (N12Target2 Q) (n12Target1U0 Q) := by
  unfold n12Target1U0 n12RegularFirst
  rw [map_regularPivot_hom (algebraMap (N12Target1 Q) (N12Target2 Q))]
  have hm := map_n12PencilOver (IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q))
    Q (n12Target1W Q) 0 0
  have hW : ⇑(IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q)) ∘ n12Target1W Q =
      n12Target2W Q := rfl
  rw [hW, map_zero] at hm
  have ha : algebraMap (N12Target1 Q) (N12Target2 Q) (n12PencilOver Q (n12Target1W Q) 0 0).a =
      (n12PencilOver Q (n12Target2W Q) 0 0).a := hm.1
  have hb : algebraMap (N12Target1 Q) (N12Target2 Q) (n12PencilOver Q (n12Target1W Q) 0 0).b =
      (n12PencilOver Q (n12Target2W Q) 0 0).b := hm.2.1
  have hc : algebraMap (N12Target1 Q) (N12Target2 Q) (n12PencilOver Q (n12Target1W Q) 0 0).c =
      (n12PencilOver Q (n12Target2W Q) 0 0).c := hm.2.2.1
  have hd : algebraMap (N12Target1 Q) (N12Target2 Q) (n12PencilOver Q (n12Target1W Q) 0 0).d =
      (n12PencilOver Q (n12Target2W Q) 0 0).d := hm.2.2.2
  simp only [regularPivot, n12Target2Z, ha, hb, hc, hd]

theorem n12Target2_den_isUnit (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    IsUnit ((n12PencilOver Q (n12Target2W Q)
        (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q).a *
        n12Target2Z Q q +
      (n12PencilOver Q (n12Target2W Q)
        (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q).b) := by
  rw [n12Target2_u0_eq]
  have hm := map_n12PencilOver (IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q))
    Q (n12Target1W Q) (n12Target1U0 Q) q
  have hW : ⇑(IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q)) ∘ n12Target1W Q =
      n12Target2W Q := rfl
  rw [hW] at hm
  have he : algebraMap (N12Target1 Q) (N12Target2 Q) (n12TargetSolveDen Q q) =
      (n12PencilOver Q (n12Target2W Q) (algebraMap _ _ (n12Target1U0 Q)) q).a * n12Target2Z Q q +
        (n12PencilOver Q (n12Target2W Q) (algebraMap _ _ (n12Target1U0 Q)) q).b := by
    simp only [n12TargetSolveDen, map_add, map_mul]
    exact congrArg₂ (· + ·) (congrArg (· * n12Target2Z Q q) hm.1) hm.2.1
  rw [← he]
  exact away_product_factor_isUnit (n12TargetSolveDen Q) (n12TargetSolveDet Q) q

theorem n12Target2_det_isUnit (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    IsUnit ((n12PencilOver Q (n12Target2W Q)
        (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q).b *
      (n12PencilOver Q (n12Target2W Q)
        (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q).c -
      (n12PencilOver Q (n12Target2W Q)
        (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q).a *
      (n12PencilOver Q (n12Target2W Q)
        (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q).d) := by
  rw [n12Target2_u0_eq]
  have hm := map_n12PencilOver (IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q))
    Q (n12Target1W Q) (n12Target1U0 Q) q
  have hW : ⇑(IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q)) ∘ n12Target1W Q =
      n12Target2W Q := rfl
  rw [hW] at hm
  have he : algebraMap (N12Target1 Q) (N12Target2 Q) (n12TargetSolveDet Q q) =
      (n12PencilOver Q (n12Target2W Q) (algebraMap _ _ (n12Target1U0 Q)) q).b *
        (n12PencilOver Q (n12Target2W Q) (algebraMap _ _ (n12Target1U0 Q)) q).c -
      (n12PencilOver Q (n12Target2W Q) (algebraMap _ _ (n12Target1U0 Q)) q).a *
        (n12PencilOver Q (n12Target2W Q) (algebraMap _ _ (n12Target1U0 Q)) q).d := by
    simp only [n12TargetSolveDet, map_sub, map_mul]
    exact congrArg₂ (· - ·) (congrArg₂ (· * ·) hm.2.1 hm.2.2.1)
      (congrArg₂ (· * ·) hm.1 hm.2.2.2)
  rw [← he]
  exact away_product_second_factor_isUnit (n12TargetSolveDen Q) (n12TargetSolveDet Q) q

/-- The four solved private variables inside `N12Target2 Q`. -/
def n12Target2U (Q : MvPolynomial (Vertex 4) K) : Fin 4 → N12Target2 Q :=
  n12RegularInverse Q (n12Target2W Q) (n12Target2Z Q)
    (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q)

/-- Regular polynomial pullback `InitRing K →ₐ[K] N12Target2 Q`. -/
def n12Pull2 (Q : MvPolynomial (Vertex 4) K) : InitRing K →ₐ[K] N12Target2 Q :=
  n12Pull (n12Target2W Q) (n12Target2U Q)

/-- Step 3 denominator: the fifth lower slope `lowerA4 1` pulled back to `N12Target2 Q`. -/
def n12TargetSlope1 (Q : MvPolynomial (Vertex 4) K) : N12Target2 Q :=
  n12Pull2 Q (lowerA4 (polyFn Q) 1)

/-- Full target local ring for the N12 chart (all 5 lower slopes & 4 discriminants inverted),
wrapped as an opaque `def` with direct instances to prevent deep `OreLocalization` backtracking. -/
def TargetN12Local (Q : MvPolynomial (Vertex 4) K) : Type _ :=
  Localization.Away (n12TargetSlope1 Q)

instance (Q : MvPolynomial (Vertex 4) K) : CommRing (TargetN12Local Q) :=
  inferInstanceAs (CommRing (Localization.Away (n12TargetSlope1 Q)))

instance (Q : MvPolynomial (Vertex 4) K) : Algebra K (TargetN12Local Q) :=
  inferInstanceAs (Algebra K (Localization.Away (n12TargetSlope1 Q)))

instance (Q : MvPolynomial (Vertex 4) K) : Algebra (N12Target2 Q) (TargetN12Local Q) :=
  inferInstanceAs (Algebra (N12Target2 Q) (Localization.Away (n12TargetSlope1 Q)))

instance (Q : MvPolynomial (Vertex 4) K) : IsScalarTower K (N12Target2 Q) (TargetN12Local Q) :=
  inferInstanceAs (IsScalarTower K (N12Target2 Q) (Localization.Away (n12TargetSlope1 Q)))

instance (Q : MvPolynomial (Vertex 4) K) :
    IsLocalization.Away (n12TargetSlope1 Q) (TargetN12Local Q) :=
  inferInstanceAs (IsLocalization.Away (n12TargetSlope1 Q) (Localization.Away (n12TargetSlope1 Q)))

/-- The canonical map `ChartRing K →ₐ[K] N12Target2 Q`. -/
def chartToTarget2 (Q : MvPolynomial (Vertex 4) K) : ChartRing K →ₐ[K] N12Target2 Q :=
  (IsScalarTower.toAlgHom K (N12Target1 Q) (N12Target2 Q)).comp
    (IsScalarTower.toAlgHom K (ChartRing K) (N12Target1 Q))

/-- The canonical map `ChartRing K →ₐ[K] TargetN12Local Q`. -/
def chartToTarget3 (Q : MvPolynomial (Vertex 4) K) : ChartRing K →ₐ[K] TargetN12Local Q :=
  (IsScalarTower.toAlgHom K (N12Target2 Q) (TargetN12Local Q)).comp (chartToTarget2 Q)

/-- Target profile evaluation in `N12Target2 Q` agrees with `rename Sum.inl (regPsi 0 P)`. -/
theorem n12Target2_rawProfile_aeval (Q : MvPolynomial (Vertex 4) K) (P : MvPolynomial (Vertex 4) K) :
    (aeval (R := K)) (chartRawProfile (n12AsStandard (n12Target2W Q) (0 : Fin 4 → N12Target2 Q)
      (n12Target2Z Q))) P =
      chartToTarget2 Q (rename Sum.inl (regPsi (0 : Vertex 4 → K) P)) := by
  have hh : ((aeval (R := K)) (chartRawProfile (n12AsStandard (n12Target2W Q) 0 (n12Target2Z Q))) :
      MvPolynomial (Vertex 4) K →ₐ[K] N12Target2 Q) =
      (chartToTarget2 Q).comp ((rename Sum.inl).comp (regPsi (0 : Vertex 4 → K))) := by
    ext v
    simp only [AlgHom.comp_apply, aeval_X, regPsi, chartRawProfile, regG15]
    cases hr : v4LowIdx v with
    | none => simp
    | some r =>
      simp only [Option.elim_some, Pi.zero_apply, map_zero, add_zero, rename_X, n12AsStandard]
      by_cases h11 : r.val < 11
      · simp [h11, n12Target2W, n12Target1W, n12ChartW, chartToTarget2]
      · simp only [h11, ↓reduceDIte, n12Target2Z, n12Target1Z, n12ChartZ, chartToTarget2,
          AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        have hr_eq : (⟨r.val - 11 + 11, by omega⟩ : Fin 15) = r :=
          Fin.ext (show r.val - 11 + 11 = r.val by omega)
        simp only [hr_eq]
  exact AlgHom.congr_fun hh P

/-! ### Forward Map `TargetN12Local Q →ₐ[K] InitN12Local Q` and Equivalence -/

/-- Forward target coordinates inside `InitN12Local Q`. -/
def n12ForwardChartVal (Q : MvPolynomial (Vertex 4) K) : (Fin 15 ⊕ Fin 11) → InitN12Local Q
  | .inl r =>
    if h : r.val < 11 then
      algebraMap (InitRing K) (InitN12Local Q) (X (initialColumn (n12DirectColumn ⟨r.val, h⟩)))
    else
      let q : Fin 4 := ⟨r.val - 11, by omega⟩
      (-(algebraMap (InitRing K) (InitN12Local Q) (lowerB4 (polyFn Q) (n12Companion q)))) *
        regularInv (n12Init_slope_isUnit Q (n12Companion q))
  | .inr r =>
    algebraMap (InitRing K) (InitN12Local Q) (X (initialColumn (n12FibreColumn r)))

/-- Stage 0 forward map `ChartRing K →ₐ[K] InitN12Local Q`. -/
def n12Forward0 (Q : MvPolynomial (Vertex 4) K) : ChartRing K →ₐ[K] InitN12Local Q :=
  aeval (n12ForwardChartVal Q)

/-- The retained initial variables in `InitN12Local Q`. -/
def n12InitW (Q : MvPolynomial (Vertex 4) K) : (Fin 11 ⊕ Fin 11) → InitN12Local Q :=
  n12Retained (fun col ↦ algebraMap (InitRing K) (InitN12Local Q) (X (initialColumn col)))

/-- The four private initial variables in `InitN12Local Q`. -/
def n12InitU (Q : MvPolynomial (Vertex 4) K) : Fin 4 → InitN12Local Q :=
  fun q ↦ algebraMap (InitRing K) (InitN12Local Q) (X (initialColumn (n12PrivateColumn q)))

omit [Infinite K] in
theorem n12Forward0_chartW (Q : MvPolynomial (Vertex 4) K) :
    (n12Forward0 Q) ∘ n12ChartW = n12InitW Q := by
  funext i
  rcases i with r | r
  · simp [n12Forward0, n12ChartW, n12ForwardChartVal, n12InitW, n12Retained, r.isLt]
  · simp [n12Forward0, n12ChartW, n12ForwardChartVal, n12InitW, n12Retained]

omit [Infinite K] in
private theorem n12ForwardChartVal_lag_eq (Q : MvPolynomial (Vertex 4) K)
    {q₁ q₂ : Fin 4} (hq : q₁ = q₂) :
    (-(algebraMap (InitRing K) (InitN12Local Q) (lowerB4 (polyFn Q) (n12Companion q₁)))) *
        regularInv (n12Init_slope_isUnit Q (n12Companion q₁)) =
      (-(algebraMap (InitRing K) (InitN12Local Q) (lowerB4 (polyFn Q) (n12Companion q₂)))) *
        regularInv (n12Init_slope_isUnit Q (n12Companion q₂)) := by
  subst hq; rfl

omit [Infinite K] in
theorem n12Forward0_chartZ (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    n12Forward0 Q (n12ChartZ q) =
      -algebraMap (InitRing K) (InitN12Local Q) (lowerB4 (polyFn Q) (n12Companion q)) *
        regularInv (n12Init_slope_isUnit Q (n12Companion q)) := by
  simp only [n12Forward0, n12ChartZ, aeval_X, n12ForwardChartVal]
  have hlt : ¬ (q.val + 11 < 11) := by omega
  rw [dif_neg hlt]
  exact n12ForwardChartVal_lag_eq Q (Fin.ext (by simp))

omit [Infinite K] in
/-- `n12Pull (n12InitW Q) (n12InitU Q)` is simply `algebraMap : InitRing K →ₐ[K] InitN12Local Q`. -/
theorem n12Pull_init_eq_algebraMap (Q : MvPolynomial (Vertex 4) K) :
    n12Pull (K := K) (n12InitW Q) (n12InitU Q) =
      IsScalarTower.toAlgHom K (InitRing K) (InitN12Local Q) := by
  ext M
  have hM : ∃ col : Fin 26, initialColumn col = M := by
    have hh : ∀ M : InitialVertex 4, ∃ col : Fin 26, initialColumn col = M := by decide
    exact hh M
  obtain ⟨col, rfl⟩ := hM
  simp only [n12Pull, aeval_X, IsScalarTower.coe_toAlgHom']
  have hfill : n12Fill (n12InitW Q) (n12InitU Q) =
      fun j ↦ algebraMap (InitRing K) (InitN12Local Q) (X (initialColumn j)) :=
    n12_fill_retained _
  rw [hfill]
  have hidx : (v5InitIdx (initialColumn col).val).getD 0 = col := by
    simp [initialColumn, v5InitIdx_v5Init]
  rw [hidx]

theorem n12Init_lowerA_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (q : Fin 4) :
    algebraMap (InitRing K) (InitN12Local Q) (lowerA4 (polyFn Q) (n12Companion q)) =
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a * n12InitU Q q +
        (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c := by
  have h := n12_pull_lowerA hMA (n12InitW Q) (n12InitU Q) (n12Companion q)
  rw [n12Pull_init_eq_algebraMap] at h
  exact h.trans (n12_lower_slope_over hMA (n12InitW Q) (n12InitU Q) q)

theorem n12Init_lowerB_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (q : Fin 4) :
    algebraMap (InitRing K) (InitN12Local Q) (lowerB4 (polyFn Q) (n12Companion q)) =
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b * n12InitU Q q +
        (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).d := by
  have h := n12_pull_lowerB hMA (n12InitW Q) (n12InitU Q) (n12Companion q)
  rw [n12Pull_init_eq_algebraMap] at h
  exact h.trans (n12_lower_constant_over hMA (n12InitW Q) (n12InitU Q) q)

theorem n12Init_disc_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (q : Fin 4) :
    algebraMap (InitRing K) (InitN12Local Q) (n12InitPrivateDisc Q q) =
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b *
          (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c -
        (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a *
          (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).d := by
  have h := n12_pull_privateDisc hMA (n12InitW Q) (n12InitU Q) q
  rw [n12Pull_init_eq_algebraMap] at h
  exact h

theorem n12Forward_den_isUnit {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (q : Fin 4) :
    IsUnit ((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a * n12Forward0 Q (n12ChartZ q) +
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b) := by
  have hA := n12Init_lowerA_eq hMA q
  have hB := n12Init_lowerB_eq hMA q
  have hD := n12Init_disc_eq hMA q
  have huA : IsUnit ((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a * n12InitU Q q +
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c) :=
    hA ▸ n12Init_slope_isUnit Q (n12Companion q)
  have huD : IsUnit ((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b *
        (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c -
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a *
        (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).d) :=
    hD ▸ n12Init_disc_isUnit Q q
  have hz : n12Forward0 Q (n12ChartZ q) =
      -((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b * n12InitU Q q +
          (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).d) * regularInv huA := by
    rw [n12Forward0_chartZ, hB]
    congr 1
    apply regularInv_eq
    rw [hA, mul_regularInv]
  rw [hz]
  apply isUnit_of_mul_isUnit_left (y := (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a *
      n12InitU Q q + (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c)
  rw [regularForward_den]
  exact huD

theorem n12Forward0_den0_isUnit {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsUnit (n12Forward0 Q (n12TargetDen0 Q)) := by
  have hm := map_n12PencilOver (n12Forward0 Q) Q n12ChartW 0 0
  rw [n12Forward0_chartW, map_zero] at hm
  have hbase0 : n12PencilOver Q (n12InitW Q) 0 0 = n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0 := by
    rfl
  rw [n12TargetDen0, map_mul, map_add, map_mul, map_sub, map_mul, map_mul,
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hbase0]
  exact (n12Forward_den_isUnit hMA 0).mul (n12Init_disc_eq hMA 0 ▸ n12Init_disc_isUnit Q 0)

/-- Stage 1 forward map `N12Target1 Q →ₐ[K] InitN12Local Q`. -/
def n12Forward1 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    N12Target1 Q →ₐ[K] InitN12Local Q :=
  awayLiftAlgHom (n12TargetDen0 Q) (n12Forward0 Q) (n12Forward0_den0_isUnit hMA)

theorem n12Forward1_u0 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    n12Forward1 hMA (n12Target1U0 Q) = n12InitU Q 0 := by
  unfold n12Target1U0 n12RegularFirst
  change (n12Forward1 hMA).toRingHom (regularPivot _ _ _ _ _ _) = _
  rw [map_regularPivot_hom (n12Forward1 hMA).toRingHom]
  have hm := map_n12PencilOver (n12Forward1 hMA) Q (n12Target1W Q) 0 0
  have hW : (n12Forward1 hMA) ∘ n12Target1W Q = n12InitW Q := by
    funext i
    simp [n12Forward1, n12Target1W, ← n12Forward0_chartW Q]
  have hZ : n12Forward1 hMA (n12Target1Z Q 0) = n12Forward0 Q (n12ChartZ 0) := by
    simp [n12Forward1, n12Target1Z]
  rw [hW, map_zero] at hm
  change regularPivot (n12Forward1 hMA _) (n12Forward1 hMA _) (n12Forward1 hMA _)
    (n12Forward1 hMA _) (n12Forward1 hMA _) _ = n12InitU Q 0
  have hA := n12Init_lowerA_eq hMA 0
  have hB := n12Init_lowerB_eq hMA 0
  have huA : IsUnit ((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).a * n12InitU Q 0 +
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).c) :=
    hA ▸ n12Init_slope_isUnit Q (n12Companion 0)
  have hz : n12Forward0 Q (n12ChartZ 0) =
      -((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).b * n12InitU Q 0 +
          (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).d) * regularInv huA := by
    rw [n12Forward0_chartZ, hB]
    congr 1
    apply regularInv_eq
    rw [hA, mul_regularInv]
  simp_rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hZ, hz]
  exact regularPivot_backward
    (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).a
    (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).b
    (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).c
    (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) 0).d
    (n12InitU Q 0) huA _

theorem n12Forward1_den2_isUnit {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsUnit (n12Forward1 hMA (n12TargetDen2 Q)) := by
  have hW : (n12Forward1 hMA) ∘ n12Target1W Q = n12InitW Q := by
    funext i; simp [n12Forward1, n12Target1W, ← n12Forward0_chartW Q]
  have hZ (q : Fin 4) : n12Forward1 hMA (n12Target1Z Q q) = n12Forward0 Q (n12ChartZ q) := by
    simp [n12Forward1, n12Target1Z]
  rw [n12TargetDen2, map_mul, map_prod, map_prod]
  apply IsUnit.mul
  · apply IsUnit.prod_iff.mpr
    intro q _
    have hm := map_n12PencilOver (n12Forward1 hMA) Q (n12Target1W Q) (n12Target1U0 Q) q
    rw [hW, n12Forward1_u0 hMA] at hm
    rw [n12TargetSolveDen, map_add, map_mul, hm.1, hm.2.1, hZ]
    exact n12Forward_den_isUnit hMA q
  · apply IsUnit.prod_iff.mpr
    intro q _
    have hm := map_n12PencilOver (n12Forward1 hMA) Q (n12Target1W Q) (n12Target1U0 Q) q
    rw [hW, n12Forward1_u0 hMA] at hm
    rw [n12TargetSolveDet, map_sub, map_mul, map_mul, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    exact n12Init_disc_eq hMA q ▸ n12Init_disc_isUnit Q q

/-- Stage 2 forward map `N12Target2 Q →ₐ[K] InitN12Local Q`. -/
def n12Forward2 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    N12Target2 Q →ₐ[K] InitN12Local Q :=
  awayLiftAlgHom (n12TargetDen2 Q) (n12Forward1 hMA) (n12Forward1_den2_isUnit hMA)

theorem n12Forward2_comp_pull2 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    (n12Forward2 hMA).comp (n12Pull2 Q) =
      IsScalarTower.toAlgHom K (InitRing K) (InitN12Local Q) := by
  have hW : (n12Forward2 hMA) ∘ n12Target2W Q = n12InitW Q := by
    funext i; simp [n12Forward2, n12Target2W, n12Forward1, n12Target1W, ← n12Forward0_chartW Q]
  have hZ (q : Fin 4) : n12Forward2 hMA (n12Target2Z Q q) = n12Forward0 Q (n12ChartZ q) := by
    simp [n12Forward2, n12Target2Z, n12Forward1, n12Target1Z]
  have hU0 : n12Forward2 hMA (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q)
      (n12Target2_den0_isUnit Q)) = n12InitU Q 0 := by
    rw [n12Target2_u0_eq]
    simp [n12Forward2, n12Forward1_u0 hMA]
  have hU : (n12Forward2 hMA) ∘ n12Target2U Q = n12InitU Q := by
    funext q
    simp only [comp_apply, n12Target2U, n12_regular_inverse_apply]
    change (n12Forward2 hMA).toRingHom (regularPivot _ _ _ _ _ _) = _
    rw [map_regularPivot_hom (n12Forward2 hMA).toRingHom]
    have hm := map_n12PencilOver (n12Forward2 hMA) Q (n12Target2W Q)
      (n12RegularFirst Q (n12Target2W Q) (n12Target2Z Q) (n12Target2_den0_isUnit Q)) q
    rw [hW, hU0] at hm
    have hA := n12Init_lowerA_eq hMA q
    have hB := n12Init_lowerB_eq hMA q
    have huA : IsUnit ((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a * n12InitU Q q +
        (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c) :=
      hA ▸ n12Init_slope_isUnit Q (n12Companion q)
    have hz : n12Forward0 Q (n12ChartZ q) =
        -((n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b * n12InitU Q q +
            (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).d) * regularInv huA := by
      rw [n12Forward0_chartZ, hB]
      congr 1
      apply regularInv_eq
      rw [hA, mul_regularInv]
    change regularPivot (n12Forward2 hMA _) (n12Forward2 hMA _) (n12Forward2 hMA _)
      (n12Forward2 hMA _) (n12Forward2 hMA _) _ = n12InitU Q q
    simp_rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hZ, hz]
    exact regularPivot_backward
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).a
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).b
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).c
      (n12PencilOver Q (n12InitW Q) (n12InitU Q 0) q).d
      (n12InitU Q q) huA _
  rw [← n12Pull_init_eq_algebraMap Q]
  ext M
  simp only [AlgHom.comp_apply, n12Pull2, n12Pull, aeval_X]
  have hfill : (n12Forward2 hMA) ∘ n12Fill (n12Target2W Q) (n12Target2U Q) =
      n12Fill (n12InitW Q) (n12InitU Q) := by
    funext col
    simp only [comp_apply, n12Fill]
    cases n12Index col with
    | inl r => exact congrFun hW (.inl r)
    | inr i =>
      cases i with
      | inl q => exact congrFun hU q
      | inr r => exact congrFun hW (.inr r)
  exact congrFun hfill ((v5InitIdx M.val).getD 0)

theorem n12Forward2_slope1_isUnit {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsUnit (n12Forward2 hMA (n12TargetSlope1 Q)) := by
  have he := AlgHom.congr_fun (n12Forward2_comp_pull2 hMA) (lowerA4 (polyFn Q) 1)
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at he
  rw [n12TargetSlope1, he]
  exact n12Init_slope_isUnit Q 1

/-- Full forward map `TargetN12Local Q →ₐ[K] InitN12Local Q`. -/
def n12LocalForward {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    TargetN12Local Q →ₐ[K] InitN12Local Q :=
  awayLiftAlgHom (n12TargetSlope1 Q) (n12Forward2 hMA) (n12Forward2_slope1_isUnit hMA)

/-- Pullback of `InitRing K` into `TargetN12Local Q`. -/
def n12Pull3 (Q : MvPolynomial (Vertex 4) K) : InitRing K →ₐ[K] TargetN12Local Q :=
  (IsScalarTower.toAlgHom K (N12Target2 Q) (TargetN12Local Q)).comp (n12Pull2 Q)

theorem n12Pull3_initDen_isUnit {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsUnit (n12Pull3 Q (n12InitDen Q)) := by
  rw [n12InitDen, map_mul, map_prod, map_prod]
  apply IsUnit.mul
  · apply IsUnit.prod_iff.mpr
    intro m _
    by_cases hm : m = 1
    · subst hm
      rw [n12Pull3, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
      exact IsLocalization.Away.algebraMap_isUnit (S := TargetN12Local Q) (n12TargetSlope1 Q)
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hm
      have hf : (1 : Fin 5).succAbove q = n12Companion q := by fin_cases q <;> rfl
      rw [hf, n12Pull3, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', n12Pull2,
        n12_pull_lowerA hMA]
      exact (n12_regular_lower_slope_isUnit hMA (n12Target2W Q) (n12Target2Z Q)
        (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q)
        (n12Target2_det_isUnit Q) q).map (algebraMap (N12Target2 Q) (TargetN12Local Q))
  · apply IsUnit.prod_iff.mpr
    intro q _
    rw [n12Pull3, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', n12Pull2,
      n12_pull_privateDisc hMA, n12Target2U, n12_regular_inverse_zero]
    exact (n12Target2_det_isUnit Q q).map (algebraMap (N12Target2 Q) (TargetN12Local Q))

/-- Full inverse map `InitN12Local Q →ₐ[K] TargetN12Local Q`. -/
def n12LocalInverse {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    InitN12Local Q →ₐ[K] TargetN12Local Q :=
  awayLiftAlgHom (K := K) (B := TargetN12Local Q) (n12InitDen Q) (n12Pull3 Q)
    (n12Pull3_initDen_isUnit hMA)

@[simp] theorem n12LocalInverse_algebraMap {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (P : InitRing K) :
    n12LocalInverse hMA (algebraMap (InitRing K) (InitN12Local Q) P) = n12Pull3 Q P :=
  awayLiftAlgHom_algebraMap (S := InitN12Local Q) (n12InitDen Q) (n12Pull3 Q)
    (n12Pull3_initDen_isUnit hMA) P

theorem n12LocalForward_comp_inverse {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    (n12LocalForward hMA).comp (n12LocalInverse hMA) = AlgHom.id K (InitN12Local Q) := by
  apply awayAlgHom_ext (K := K) (n12InitDen Q)
  intro P
  simp only [AlgHom.comp_apply, AlgHom.id_apply, n12LocalInverse_algebraMap,
    n12Pull3, IsScalarTower.coe_toAlgHom', n12LocalForward, awayLiftAlgHom_algebraMap]
  exact AlgHom.congr_fun (n12Forward2_comp_pull2 hMA) P

private theorem n12LocalInverse_lag {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (q : Fin 4) :
    n12LocalInverse hMA
        ((-(algebraMap (InitRing K) (InitN12Local Q) (lowerB4 (polyFn Q) (n12Companion q)))) *
          regularInv (n12Init_slope_isUnit Q (n12Companion q))) =
      algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Target2Z Q q) := by
  rw [map_mul, map_neg, n12LocalInverse_algebraMap]
  change -(n12Pull3 Q (lowerB4 (polyFn Q) (n12Companion q))) *
      (n12LocalInverse hMA).toRingHom (regularInv (n12Init_slope_isUnit Q (n12Companion q))) = _
  rw [map_regularInv_hom (n12LocalInverse hMA).toRingHom]
  have heq := n12_regular_lower_equation hMA (n12Target2W Q) (n12Target2Z Q)
    (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q) q
  have hA : n12Pull2 Q (lowerA4 (polyFn Q) (n12Companion q)) =
      eval₂ (algebraMap K (N12Target2 Q))
        (n12Lower (n12Fill (n12Target2W Q) (n12Target2U Q)) (n12Companion q)) (pderiv top4V Q) :=
    n12_pull_lowerA hMA _ _ _
  have hB : n12Pull2 Q (lowerB4 (polyFn Q) (n12Companion q)) =
      eval₂ (algebraMap K (N12Target2 Q))
        (n12Lower (n12Fill (n12Target2W Q) (n12Target2U Q)) (n12Companion q)) (killVarBT top4V Q) :=
    n12_pull_lowerB hMA _ _ _
  have hsum : n12Pull3 Q (lowerA4 (polyFn Q) (n12Companion q)) *
      algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Target2Z Q q) +
      n12Pull3 Q (lowerB4 (polyFn Q) (n12Companion q)) = 0 := by
    simp only [n12Pull3, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [hA, hB, ← map_mul, ← map_add]
    simpa [n12Target2U] using congrArg (algebraMap (N12Target2 Q) (TargetN12Local Q)) heq
  have hinv := mul_regularInv ((n12Init_slope_isUnit Q (n12Companion q)).map
    (n12LocalInverse hMA).toRingHom)
  have hinv' : n12Pull3 Q (lowerA4 (polyFn Q) (n12Companion q)) *
      regularInv ((n12Init_slope_isUnit Q (n12Companion q)).map
        (n12LocalInverse hMA).toRingHom) = 1 := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      n12LocalInverse_algebraMap] using hinv
  linear_combination
    -regularInv ((n12Init_slope_isUnit Q (n12Companion q)).map (n12LocalInverse hMA).toRingHom) * hsum +
    algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Target2Z Q q) * hinv'

theorem n12LocalInverse_comp_forward {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    (n12LocalInverse hMA).comp (n12LocalForward hMA) = AlgHom.id K (TargetN12Local Q) := by
  have hcomp : (n12LocalInverse hMA).comp (n12Forward0 Q) = chartToTarget3 Q := by
    ext i
    simp only [AlgHom.comp_apply, n12Forward0, aeval_X, chartToTarget3, chartToTarget2,
      IsScalarTower.coe_toAlgHom']
    rcases i with r | r
    · by_cases hr : r.val < 11
      · simp only [n12ForwardChartVal, hr, ↓reduceDIte, n12LocalInverse_algebraMap, n12Pull3,
          AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', n12Pull2, n12Pull, aeval_X]
        have hidx : (v5InitIdx (initialColumn (n12DirectColumn ⟨r.val, hr⟩)).val).getD 0 =
            n12DirectColumn ⟨r.val, hr⟩ := by simp [initialColumn, v5InitIdx_v5Init]
        rw [hidx, n12Fill_direct]
        simp [n12Target2W, n12Target1W, n12ChartW]
      · simp only [n12ForwardChartVal]
        rw [dif_neg hr]
        rw [n12ForwardChartVal_lag_eq Q (q₂ := ⟨r.val - 11, by omega⟩) (Fin.ext rfl)]
        have hlag := n12LocalInverse_lag hMA ⟨r.val - 11, by omega⟩
        rw [hlag]
        simp only [n12Target2Z, n12Target1Z, n12ChartZ]
        have hqr : (⟨r.val - 11 + 11, by omega⟩ : Fin 15) = r :=
          Fin.ext (show r.val - 11 + 11 = r.val by omega)
        simp only [hqr]
    · simp only [n12ForwardChartVal, n12LocalInverse_algebraMap, n12Pull3,
        AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', n12Pull2, n12Pull, aeval_X]
      have hidx : (v5InitIdx (initialColumn (n12FibreColumn r)).val).getD 0 =
          n12FibreColumn r := by simp [initialColumn, v5InitIdx_v5Init]
      rw [hidx, n12Fill_fibre]
      rfl
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (S := TargetN12Local Q) (Submonoid.powers (n12TargetSlope1 Q))
  trans ((n12LocalInverse hMA).toRingHom.comp (n12Forward2 hMA).toRingHom)
  · exact RingHom.ext fun x₂ ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, n12LocalForward, awayLiftAlgHom_algebraMap]
  · symm
    trans (algebraMap (N12Target2 Q) (TargetN12Local Q))
    · exact RingHom.ext fun _ ↦ rfl
    · symm
      apply IsLocalization.ringHom_ext (S := N12Target2 Q) (Submonoid.powers (n12TargetDen2 Q))
      trans ((n12LocalInverse hMA).toRingHom.comp (n12Forward1 hMA).toRingHom)
      · exact RingHom.ext fun x₁ ↦ by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            n12Forward2, awayLiftAlgHom_algebraMap]
      · apply IsLocalization.ringHom_ext (S := N12Target1 Q) (Submonoid.powers (n12TargetDen0 Q))
        exact RingHom.ext fun P ↦ by
          have he := AlgHom.congr_fun hcomp P
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            n12Forward1, awayLiftAlgHom_algebraMap, chartToTarget3, chartToTarget2,
            AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] using he

/-- Exact algebra equivalence `InitN12Local Q ≃ₐ[K] TargetN12Local Q` for the alternative N12 chart. -/
def n12ChartEquiv {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    InitN12Local Q ≃ₐ[K] TargetN12Local Q :=
  AlgEquiv.ofAlgHom (n12LocalInverse hMA) (n12LocalForward hMA)
    (n12LocalInverse_comp_forward hMA) (n12LocalForward_comp_inverse hMA)

/-! ### Step 7a: Alternative Anchor Unit `eval (baseInit x) (G 1) ≠ 0` -/

/-- The alternative-anchor unit theorem: on the regular N12 locus (`A, c1, g1 ≠ 0`, with NO
assumption on `g0`), the face-1 common factor `G 1` is nonzero at `baseInit x`. -/
theorem n12_anchor_unit_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hI : Irreducible Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : hatA Q 1 = G 1 * D) (hfacB : hatB Q 1 = -G 1 * N) :
    eval (baseInit x) (G 1) ≠ 0 := by
  have hy := eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1
  -- Point evaluation on `N12Target2 Q` via `n12InitAtPoint ∘ n12Forward2`
  let ev2 : N12Target2 Q →ₐ[K] K := (n12InitAtPoint Q (baseInit x) hy).comp (n12Forward2 hMA)
  have hev2_pull (P : InitRing K) : ev2 (n12Pull2 Q P) = eval (baseInit x) P := by
    change n12InitAtPoint Q (baseInit x) hy ((n12Forward2 hMA).comp (n12Pull2 Q) P) = _
    rw [n12Forward2_comp_pull2 hMA]
    simp
  -- Show `N12Target2 Q` is a localization of the UFD `ChartRing K`
  obtain ⟨⟨r₂, m₂⟩, hrm₂⟩ := IsLocalization.surj (Submonoid.powers (n12TargetDen0 Q))
    (n12TargetDen2 Q)
  let M₂ : Submonoid (ChartRing K) := Submonoid.powers (n12TargetDen0 Q) ⊔ Submonoid.powers r₂
  have hloc2 : IsLocalization M₂ (N12Target2 Q) :=
    isLocalization_sup_powers_away (Submonoid.powers (n12TargetDen0 Q)) (n12TargetDen2 Q) hrm₂
  -- `pderiv top4V Q` and `killVarBT top4V Q` remain coprime in `N12Target2 Q`
  have hp : pderiv top4V Q ≠ 0 := by
    intro hz
    have he := (eval_layB_A_B hMA x (0 : Fin 5)).1
    rw [hz, map_zero] at he
    exact hA he.symm
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  let A := regPsi (0 : Vertex 4 → K) (pderiv top4V Q)
  let B := regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)
  have hraw : A ≠ 0 := by
    intro hz
    have he := congrArg (regIota (0 : Vertex 4 → K)) hz
    rw [regIota_regPsi _ hdA, map_zero] at he
    exact hp he
  -- Check `chartToTarget2 Q (rename Sum.inl A) ≠ 0` using `ev2`!
  have hden0_ne : n12TargetDen0 Q ≠ 0 := by
    intro hz
    have hu := (n12Forward0_den0_isUnit hMA).map (n12InitAtPoint Q (baseInit x) hy).toRingHom
    rw [hz, map_zero] at hu
    exact isUnit_iff_ne_zero.mp hu (map_zero _)
  have hdom1 : IsDomain (N12Target1 Q) := isDomain_away hden0_ne
  have hden2_ne : n12TargetDen2 Q ≠ 0 := by
    intro hz
    have hu := (n12Forward1_den2_isUnit hMA).map (n12InitAtPoint Q (baseInit x) hy).toRingHom
    rw [hz, map_zero] at hu
    exact isUnit_iff_ne_zero.mp hu (map_zero _)
  have hinj1 : Function.Injective (algebraMap (ChartRing K) (N12Target1 Q)) :=
    IsLocalization.injective (N12Target1 Q) (powers_le_nonZeroDivisors_of_noZeroDivisors hden0_ne)
  have hinj2 : Function.Injective (algebraMap (N12Target1 Q) (N12Target2 Q)) :=
    IsLocalization.injective (N12Target2 Q) (powers_le_nonZeroDivisors_of_noZeroDivisors hden2_ne)
  have hinj : Function.Injective (chartToTarget2 Q) := hinj2.comp hinj1
  have hrename : (rename Sum.inl A : ChartRing K) ≠ 0 := by
    simpa only [map_zero] using (rename_injective Sum.inl Sum.inl_injective).ne hraw
  have hlocal : algebraMap (ChartRing K) (N12Target2 Q) (rename Sum.inl A) ≠ 0 := by
    change chartToTarget2 Q (rename Sum.inl A) ≠ 0
    simpa only [map_zero] using hinj.ne hrename
  have hcop : IsRelPrime
      (chartToTarget2 Q (rename Sum.inl A))
      (chartToTarget2 Q (rename Sum.inl B)) :=
    isRelPrime_localize M₂ hlocal
      (isRelPrime_chart_target hraw
        (isRelPrime_regPsi (0 : Vertex 4 → K) hdA hdB
          (isRelPrime_pderiv_killVarBT (hMA top4V) hI hp)))
  obtain ⟨hcA, hcB⟩ := n12_regular_upper_clearing hMA (n12Target2W Q) (n12Target2Z Q)
    (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q)
  rw [n12Target2_rawProfile_aeval] at hcA hcB
  have hu := n12_regular_upper_scale_isUnit hMA (n12Target2W Q) (n12Target2Z Q)
    (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q) (n12Target2_det_isUnit Q)
  have hv := unit_of_coprime_chart (n12Pull2 Q).toRingHom ev2.toRingHom
    hfacA hfacB hcA hcB hu hcop
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hev2_pull] using hv

end N12LocalChart

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
