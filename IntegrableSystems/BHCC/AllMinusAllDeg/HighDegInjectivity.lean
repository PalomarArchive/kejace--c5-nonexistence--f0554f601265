module

public import IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.ThirdJet
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D4_PP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D4_PM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D4_MP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D4_MM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D5_PP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D5_PM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D5_MP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D5_MM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D6_PP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D6_PM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D6_MP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D6_MM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D7_PP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D7_PM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D7_MP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D7_MM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D8_PP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D8_PM
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D8_MP
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.D8_MM

/-!
# All-degree injectivity of `defectEval` for `d ≥ 4`

Combines the 20 pure-kernel `ZMod 3` `C₂ × C₂` block certificates for degrees `4..8`,
`HarmonicSpace.deg4_eq_zero_of_four_blocks`, `HarmonicSpace.ker_delta_eq_zero_of_four_blocks`,
`LinearFaces.defectEval_delta_of_zero`, `ThirdJet.ker_defectEval_deg3`, and
`HarmonicSpace.deltaStep_injective_of_ge_eight` to prove `defectEval_injective_of_ge_four`:
for EVERY `d ≥ 4`, any homogeneous squarefree `F` of degree `d` with `∀ z i, defectEval F z i = 0`
satisfies `F = 0`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge

/-- Linear defect operator `T_d : V d K →ₗ[K] (InitialData 4 K → Fin 5 → K)`. -/
noncomputable def defectLinearMap (K : Type*) [CommRing K] (d : ℕ) :
    V d K →ₗ[K] (InitialData 4 K → Fin 5 → K) where
  toFun f z i := defectEval (toMvPoly d f) z i
  map_add' f g := by ext z i; simp [map_add, defectEval_add]
  map_smul' c f := by ext z i; simp [map_smul, defectEval_smul]

private theorem defectLinearMap_actRev4 {K : Type*} [CommRing K] (d : ℕ) (f : V d K)
    (hf : defectLinearMap K d f = 0) : defectLinearMap K d (actRev4 d f) = 0 := by
  ext z i
  change defectEval (toMvPoly d (actRev4 d f)) z i = 0
  rw [toMvPoly_actRev4]
  have hrev : (rev4 : Vertex 4 → Vertex 4) = rev4V := by funext v; rfl
  rw [hrev]
  exact defectEval_rename_rev4 (fun z' i' ↦ congrFun (congrFun hf z') i') z i

private theorem defectLinearMap_actAnti4 {K : Type*} [CommRing K] (d : ℕ) (f : V d K)
    (hf : defectLinearMap K d f = 0) : defectLinearMap K d (actAnti4 d f) = 0 := by
  ext z i
  change defectEval (toMvPoly d (actAnti4 d f)) z i = 0
  rw [toMvPoly_actAnti4]
  have hanti : (anti4 : Vertex 4 → Vertex 4) = anti4V := by funext v; rfl
  rw [hanti]
  exact defectEval_rename_anti4 (fun z' i' ↦ congrFun (congrFun hf z') i') z i

/-- Helper: extract per-element `hlen`, `hnodup`, `hlt` from a certificate's `basis_nodup_ok`. -/
private theorem basis_elem_props {deg : ℕ} {basis : List (List (Nat × Nat))}
    (hchk : basis.all (fun ps ↦ ps.length == deg &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * deg) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    {k : Nat} (hk : k < basis.length) :
    let ps := basis.getD k []
    ps.length = deg ∧
    (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * deg ∧
    ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16 := by
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have hmem : basis.getD k [] ∈ basis := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk _ hmem
  exact ⟨h1, h2, h3⟩

/-- Helper: convert a block certificate into `Function.Injective (fun c ↦ T (∑ k, c k • v k))`. -/
private theorem block_injective_to_linear {K : Type*} [Field K] [CharZero K]
    {d N : ℕ} {negR negA : Bool} {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (hinj : ∀ (c : Fin N → K),
      (∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
        ∑ k : Fin N,
          (defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K) * c k = 0) →
      ∀ k : Fin N, c k = 0) :
    Function.Injective fun c : Fin N → K ↦
      defectLinearMap K (d + 1) (∑ k : Fin N, c k • symBasisVec (d + 1) negR negA (basis.getD k.val [])) := by
  intro c₁ c₂ heq
  have hdiff : defectLinearMap K (d + 1)
      (∑ k : Fin N, (c₁ k - c₂ k) • symBasisVec (d + 1) negR negA (basis.getD k.val [])) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, map_sub, heq, sub_self]
  have hzero : ∀ k : Fin N, c₁ k - c₂ k = 0 := by
    apply hinj
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) fi
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      defectLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp := basis_elem_props hchk (by omega : k.val < basis.length)
    rw [defectEval_symBasisVec_eq negR negA _ hp.1 hp.2.1 hp.2.2 pt fi, smul_eq_mul, mul_comm]
  funext k; exact sub_eq_zero.mp (hzero k)

set_option maxRecDepth 20000 in
/-- Helper: same for Degree 4 `(+, +)` extended with `F0_deg4`. -/
private theorem block_injective_withF0_to_linear {K : Type*} [Field K] [CharZero K] :
    Function.Injective fun p : K × (Fin Certs.D4_PP.N0 → K) ↦
      defectLinearMap K 4
        (p.1 • F0_deg4 +
          ∑ k : Fin Certs.D4_PP.N0,
            p.2 k • symBasisVec 4 Certs.D4_PP.negR Certs.D4_PP.negA (Certs.D4_PP.basis.getD k.val [])) := by
  have hlen_b : Certs.D4_PP.basis.length = Certs.D4_PP.N0 := rfl
  intro p₁ p₂ heq
  have hdiff : defectLinearMap K 4
      ((p₁.1 - p₂.1) • F0_deg4 +
        ∑ k : Fin Certs.D4_PP.N0,
          (p₁.2 k - p₂.2 k) • symBasisVec 4 Certs.D4_PP.negR Certs.D4_PP.negA
            (Certs.D4_PP.basis.getD k.val [])) = 0 := by
    have : (p₁.1 - p₂.1) • (F0_deg4 (R := K)) +
        ∑ k : Fin Certs.D4_PP.N0,
          (p₁.2 k - p₂.2 k) • symBasisVec 4 Certs.D4_PP.negR Certs.D4_PP.negA
            (Certs.D4_PP.basis.getD k.val []) =
        (p₁.1 • F0_deg4 + ∑ k, p₁.2 k • symBasisVec 4 Certs.D4_PP.negR Certs.D4_PP.negA
          (Certs.D4_PP.basis.getD k.val [])) -
        (p₂.1 • F0_deg4 + ∑ k, p₂.2 k • symBasisVec 4 Certs.D4_PP.negR Certs.D4_PP.negA
          (Certs.D4_PP.basis.getD k.val [])) := by
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    dsimp only at heq
    rw [this, map_sub, heq, sub_self]
  let c : Fin (Certs.D4_PP.N0 + 1) → K := fun k ↦
    if hk : k.val < Certs.D4_PP.N0 then p₁.2 ⟨k.val, hk⟩ - p₂.2 ⟨k.val, hk⟩
    else p₁.1 - p₂.1
  have hzero : ∀ k : Fin (Certs.D4_PP.N0 + 1), c k = 0 := by
    apply Certs.D4_PP.block_injective
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) fi
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      defectLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [Fin.sum_univ_castSucc, ← h0]
    rw [add_comm ((p₁.1 - p₂.1) • _)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, Fin.val_castSucc, k.isLt, ↓reduceIte, ↓reduceDIte]
      have hp := basis_elem_props Certs.D4_PP.basis_nodup_ok (by omega : k.val < Certs.D4_PP.basis.length)
      rw [defectEval_symBasisVec_eq Certs.D4_PP.negR Certs.D4_PP.negA _ hp.1 hp.2.1 hp.2.2 pt fi,
        smul_eq_mul, mul_comm]
    · have hnot : ¬ (Fin.last Certs.D4_PP.N0).val < Certs.D4_PP.N0 := by simp
      simp only [c, hnot, ↓reduceIte, ↓reduceDIte]
      rw [defectEval_F0_deg4_eq pt fi, smul_eq_mul, mul_comm]
  apply Prod.ext
  · have := hzero (Fin.last Certs.D4_PP.N0)
    have hnot : ¬ (Fin.last Certs.D4_PP.N0).val < Certs.D4_PP.N0 := by simp
    simp only [c, hnot, ↓reduceDIte] at this
    exact sub_eq_zero.mp this
  · funext k
    have := hzero (Fin.castSucc k)
    simp only [c, Fin.val_castSucc, k.isLt, ↓reduceDIte] at this
    exact sub_eq_zero.mp this

private theorem sym_ker_all {K : Type*} [CommRing K] {d N : ℕ} {negR negA : Bool}
    {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (k : Fin N) :
    symBasisVec (K := K) (d + 1) negR negA (basis.getD k.val []) ∈ LinearMap.ker (deltaStep d (R := K)) := by
  have hp := basis_elem_props hchk (by omega : k.val < basis.length)
  exact symBasisVec_mem_ker_delta negR negA _ hp.1 hp.2.1 hp.2.2

set_option maxRecDepth 20000 in
/-- Degree 4 injectivity on `{f ∈ V 4 K | δ f ∈ span {e_3(g X)}}`. -/
theorem deg4_defectEval_injective {K : Type*} [Field K] [CharZero K]
    (f : V 4 K)
    (hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSigned 3)})
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval (toMvPoly 4 f) z i = 0) :
    f = 0 := by
  apply deg4_eq_zero_of_four_blocks (defectLinearMap K 4)
    (defectLinearMap_actRev4 4) (defectLinearMap_actAnti4 4)
    (fun k : Fin Certs.D4_PP.N0 ↦ symBasisVec 4 false false (Certs.D4_PP.basis.getD k.val []))
    (fun k : Fin Certs.D4_PM.N ↦ symBasisVec 4 false true (Certs.D4_PM.basis.getD k.val []))
    (fun k : Fin Certs.D4_MP.N ↦ symBasisVec 4 true false (Certs.D4_MP.basis.getD k.val []))
    (fun k : Fin Certs.D4_MM.N ↦ symBasisVec 4 true true (Certs.D4_MM.basis.getD k.val []))
    (sym_ker_all rfl Certs.D4_PP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D4_PM.basis_nodup_ok)
    (sym_ker_all rfl Certs.D4_MP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D4_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false false (Certs.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false false (Certs.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false true (Certs.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false true (Certs.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true false (Certs.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true false (Certs.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true true (Certs.D4_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true true (Certs.D4_MM.basis.getD k.val []))
    block_injective_withF0_to_linear
    (block_injective_to_linear rfl Certs.D4_PM.basis_nodup_ok Certs.D4_PM.block_injective)
    (block_injective_to_linear rfl Certs.D4_MP.basis_nodup_ok Certs.D4_MP.block_injective)
    (block_injective_to_linear rfl Certs.D4_MM.basis_nodup_ok Certs.D4_MM.block_injective)
    (by decide)
    f hspan (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
/-- Degree 5 harmonic injectivity. -/
theorem deg5_ker_delta_defectEval_injective {K : Type*} [Field K] [CharZero K]
    (f : V 5 K) (hf : f ∈ LinearMap.ker (deltaStep 4 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval (toMvPoly 5 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectLinearMap K 5)
    (defectLinearMap_actRev4 5) (defectLinearMap_actAnti4 5)
    (fun k : Fin Certs.D5_PP.N ↦ symBasisVec 5 false false (Certs.D5_PP.basis.getD k.val []))
    (fun k : Fin Certs.D5_PM.N ↦ symBasisVec 5 false true (Certs.D5_PM.basis.getD k.val []))
    (fun k : Fin Certs.D5_MP.N ↦ symBasisVec 5 true false (Certs.D5_MP.basis.getD k.val []))
    (fun k : Fin Certs.D5_MM.N ↦ symBasisVec 5 true true (Certs.D5_MM.basis.getD k.val []))
    (sym_ker_all rfl Certs.D5_PP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D5_PM.basis_nodup_ok)
    (sym_ker_all rfl Certs.D5_MP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D5_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 false false (Certs.D5_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 false false (Certs.D5_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 false true (Certs.D5_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 false true (Certs.D5_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 true false (Certs.D5_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 true false (Certs.D5_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 true true (Certs.D5_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 true true (Certs.D5_MM.basis.getD k.val []))
    (block_injective_to_linear rfl Certs.D5_PP.basis_nodup_ok Certs.D5_PP.block_injective)
    (block_injective_to_linear rfl Certs.D5_PM.basis_nodup_ok Certs.D5_PM.block_injective)
    (block_injective_to_linear rfl Certs.D5_MP.basis_nodup_ok Certs.D5_MP.block_injective)
    (block_injective_to_linear rfl Certs.D5_MM.basis_nodup_ok Certs.D5_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
/-- Degree 6 harmonic injectivity. -/
theorem deg6_ker_delta_defectEval_injective {K : Type*} [Field K] [CharZero K]
    (f : V 6 K) (hf : f ∈ LinearMap.ker (deltaStep 5 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval (toMvPoly 6 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectLinearMap K 6)
    (defectLinearMap_actRev4 6) (defectLinearMap_actAnti4 6)
    (fun k : Fin Certs.D6_PP.N ↦ symBasisVec 6 false false (Certs.D6_PP.basis.getD k.val []))
    (fun k : Fin Certs.D6_PM.N ↦ symBasisVec 6 false true (Certs.D6_PM.basis.getD k.val []))
    (fun k : Fin Certs.D6_MP.N ↦ symBasisVec 6 true false (Certs.D6_MP.basis.getD k.val []))
    (fun k : Fin Certs.D6_MM.N ↦ symBasisVec 6 true true (Certs.D6_MM.basis.getD k.val []))
    (sym_ker_all rfl Certs.D6_PP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D6_PM.basis_nodup_ok)
    (sym_ker_all rfl Certs.D6_MP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D6_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 false false (Certs.D6_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 false false (Certs.D6_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 false true (Certs.D6_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 false true (Certs.D6_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 true false (Certs.D6_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 true false (Certs.D6_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 true true (Certs.D6_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 true true (Certs.D6_MM.basis.getD k.val []))
    (block_injective_to_linear rfl Certs.D6_PP.basis_nodup_ok Certs.D6_PP.block_injective)
    (block_injective_to_linear rfl Certs.D6_PM.basis_nodup_ok Certs.D6_PM.block_injective)
    (block_injective_to_linear rfl Certs.D6_MP.basis_nodup_ok Certs.D6_MP.block_injective)
    (block_injective_to_linear rfl Certs.D6_MM.basis_nodup_ok Certs.D6_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
/-- Degree 7 harmonic injectivity. -/
theorem deg7_ker_delta_defectEval_injective {K : Type*} [Field K] [CharZero K]
    (f : V 7 K) (hf : f ∈ LinearMap.ker (deltaStep 6 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval (toMvPoly 7 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectLinearMap K 7)
    (defectLinearMap_actRev4 7) (defectLinearMap_actAnti4 7)
    (fun k : Fin Certs.D7_PP.N ↦ symBasisVec 7 false false (Certs.D7_PP.basis.getD k.val []))
    (fun k : Fin Certs.D7_PM.N ↦ symBasisVec 7 false true (Certs.D7_PM.basis.getD k.val []))
    (fun k : Fin Certs.D7_MP.N ↦ symBasisVec 7 true false (Certs.D7_MP.basis.getD k.val []))
    (fun k : Fin Certs.D7_MM.N ↦ symBasisVec 7 true true (Certs.D7_MM.basis.getD k.val []))
    (sym_ker_all rfl Certs.D7_PP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D7_PM.basis_nodup_ok)
    (sym_ker_all rfl Certs.D7_MP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D7_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 false false (Certs.D7_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 false false (Certs.D7_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 false true (Certs.D7_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 false true (Certs.D7_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 true false (Certs.D7_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 true false (Certs.D7_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 true true (Certs.D7_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 true true (Certs.D7_MM.basis.getD k.val []))
    (block_injective_to_linear rfl Certs.D7_PP.basis_nodup_ok Certs.D7_PP.block_injective)
    (block_injective_to_linear rfl Certs.D7_PM.basis_nodup_ok Certs.D7_PM.block_injective)
    (block_injective_to_linear rfl Certs.D7_MP.basis_nodup_ok Certs.D7_MP.block_injective)
    (block_injective_to_linear rfl Certs.D7_MM.basis_nodup_ok Certs.D7_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
/-- Degree 8 harmonic injectivity. -/
theorem deg8_ker_delta_defectEval_injective {K : Type*} [Field K] [CharZero K]
    (f : V 8 K) (hf : f ∈ LinearMap.ker (deltaStep 7 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval (toMvPoly 8 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectLinearMap K 8)
    (defectLinearMap_actRev4 8) (defectLinearMap_actAnti4 8)
    (fun k : Fin Certs.D8_PP.N ↦ symBasisVec 8 false false (Certs.D8_PP.basis.getD k.val []))
    (fun k : Fin Certs.D8_PM.N ↦ symBasisVec 8 false true (Certs.D8_PM.basis.getD k.val []))
    (fun k : Fin Certs.D8_MP.N ↦ symBasisVec 8 true false (Certs.D8_MP.basis.getD k.val []))
    (fun k : Fin Certs.D8_MM.N ↦ symBasisVec 8 true true (Certs.D8_MM.basis.getD k.val []))
    (sym_ker_all rfl Certs.D8_PP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D8_PM.basis_nodup_ok)
    (sym_ker_all rfl Certs.D8_MP.basis_nodup_ok)
    (sym_ker_all rfl Certs.D8_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 false false (Certs.D8_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 false false (Certs.D8_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 false true (Certs.D8_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 false true (Certs.D8_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 true false (Certs.D8_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 true false (Certs.D8_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 true true (Certs.D8_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 true true (Certs.D8_MM.basis.getD k.val []))
    (block_injective_to_linear rfl Certs.D8_PP.basis_nodup_ok Certs.D8_PP.block_injective)
    (block_injective_to_linear rfl Certs.D8_PM.basis_nodup_ok Certs.D8_PM.block_injective)
    (block_injective_to_linear rfl Certs.D8_MP.basis_nodup_ok Certs.D8_MP.block_injective)
    (block_injective_to_linear rfl Certs.D8_MM.basis_nodup_ok Certs.D8_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

/-- **Master all-degree injectivity (`d ≥ 4`):**
For every `d ≥ 4` over any characteristic-zero field `K`, if `F` is homogeneous squarefree of
degree `d` and `∀ z i, defectEval F z i = 0`, then `F = 0`. -/
theorem defectEval_injective_of_ge_four {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 4 ≤ d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval F z i = 0) :
    F = 0 := by
  -- Prove by induction on `d` that `∀ f : V d K, (∀ z i, defectEval (toMvPoly d f) z i = 0) → f = 0`!
  suffices hV : ∀ (n : ℕ), 4 ≤ n → ∀ (f : V n K),
      (∀ (z : InitialData 4 K) (i : Fin 5), defectEval (toMvPoly n f) z i = 0) → f = 0 by
    have hf0 : ofMvPoly d F = 0 := hV d hd (ofMvPoly d F) (by rwa [toMvPoly_ofMvPoly, hF])
    rw [← hF, ← toMvPoly_ofMvPoly, hf0, map_zero]
  intro n
  induction n with
  | zero => intro h4; omega
  | succ m ih =>
    intro h4 f hf
    have hdelta_def : ∀ (z : InitialData 4 K) (i : Fin 5),
        defectEval (toMvPoly m (deltaStep m f)) z i = 0 := by
      intro z i
      rw [toMvPoly_deltaStep]
      have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      exact defectEval_delta_of_zero hf z i
    by_cases hm3 : m = 3
    · subst hm3
      have hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSigned 3)} := by
        have h3 := ker_defectEval_deg3 (toMvPoly 3 (deltaStep 3 f))
          (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
        rwa [ofMvPoly_toMvPoly] at h3
      exact deg4_defectEval_injective f hspan hf
    · have hm4 : 4 ≤ m := by omega
      have hker : deltaStep m f = 0 := ih hm4 (deltaStep m f) hdelta_def
      by_cases hm4' : m = 4
      · subst hm4'; exact deg5_ker_delta_defectEval_injective f (LinearMap.mem_ker.mpr hker) hf
      · by_cases hm5 : m = 5
        · subst hm5; exact deg6_ker_delta_defectEval_injective f (LinearMap.mem_ker.mpr hker) hf
        · by_cases hm6 : m = 6
          · subst hm6; exact deg7_ker_delta_defectEval_injective f (LinearMap.mem_ker.mpr hker) hf
          · by_cases hm7 : m = 7
            · subst hm7; exact deg8_ker_delta_defectEval_injective f (LinearMap.mem_ker.mpr hker) hf
            · by_cases hm15 : m ≤ 15
              · exact deltaStep_injective_of_ge_eight (by omega) hm15 (by simpa [map_zero] using hker)
              · funext ⟨S, hS⟩
                have hcard : S.card = m + 1 := hS
                have hle : S.card ≤ 16 := by
                  calc S.card ≤ Fintype.card (Vertex 4) := Finset.card_le_univ S
                    _ = 16 := card_vertex4
                omega

end IntegrableSystems.BHCC.AllMinusAllDeg
