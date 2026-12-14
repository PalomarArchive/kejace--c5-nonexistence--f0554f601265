module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCubicInfrastructure
public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectOffdiag
import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg3Sym

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem deg3_sym_span_elemSym {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 3 F = F)
    (hsym : ∀ z i, symDefectPlus F z i = 0) : ∃ a : K, F = C a * elemSym 3 := by
  let Cplus := F
  have hCplus_hom : homogSqPart 3 Cplus = Cplus := hF
  set c012 : K := Cplus.coeff (sqExp ({maskToV4 0, maskToV4 1, maskToV4 2} : Finset (Vertex 4)))
  set Ctilde := Cplus - C c012 * elemSym 3
  have hCtilde_hom : homogSqPart 3 Ctilde = Ctilde := by
    rw [homogSqPart_sub, hCplus_hom, homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_left rfl]
  have hCtilde_012 : Ctilde.coeff (sqExp ({maskToV4 0, maskToV4 1, maskToV4 2} : Finset (Vertex 4))) = 0 := by
    rw [coeff_sub, coeff_C_mul, coeff_elemSym_sqExp, ite_eq_left (by decide), mul_one, sub_self]
  have hM559 : deg3SymMasks.length = 559 := by decide +kernel
  have hMlt : ∀ m ∈ deg3SymMasks, m < 65536 := by
    have hall : deg3SymMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have hMnd : deg3SymMasks.Nodup := nodup_of_idxTrie_check deg3SymMasks (by decide +kernel)
  have hMcard : ∀ k : Fin 559, (finsetOfMask (deg3SymMasks.getD k.val 0)).card = 3 := by
    have hall : deg3SymMasks.all (fun m ↦ decide ((finsetOfMask m).card = 3)) = true := by decide +kernel
    intro k; have hk : k.val < deg3SymMasks.length := hM559.symm ▸ k.isLt
    exact of_decide_eq_true (List.all_eq_true.mp hall _ (by have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk]))
  have hcov_all : ∀ a b c : Fin 16, a < b → b < c →
      let m := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
      m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by decide +kernel
  let c559 : Fin 559 → K := fun k ↦ Ctilde.coeff (sqExp (finsetOfMask (deg3SymMasks.getD k.val 0)))
  have hkill : (∀ k : Fin 559, c559 k = 0) ∧ (∀ p : Fin 55, (0 : Fin 55 → K) p = 0) := by
    refine deg3_sym_and_W10_kill_of_chunks Certs.Deg3Sym.colMasks_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg3Sym.brows_ok
      Certs.Deg3Sym.cov_ok Certs.Deg3Sym.allChunks_ok c559 (0 : Fin 55 → K) ?_
    intro pt faceIdx _ hf1 hf4
    have hi : faceIdx < 5 := by omega
    let i : Fin 5 := ⟨faceIdx, hi⟩
    have hC_sum : ∑ k : Fin 559, (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * c559 k =
        symDefectPlus Ctilde (initOfPt pt) i := by
      rw [show symDefectPlus Ctilde (initOfPt pt) i =
            if false then antiDefectPlus Ctilde (initOfPt pt) i else symDefectPlus Ctilde (initOfPt pt) i from rfl,
          pairDefect_homog_initOfPt false hCtilde_hom pt i]
      let emb : Fin 559 ↪ Finset (Vertex 4) :=
        ⟨fun k ↦ finsetOfMask (deg3SymMasks.getD k.val 0), fun x y hxy ↦ by
          have hx : x.val < deg3SymMasks.length := hM559.symm ▸ x.isLt
          have hy : y.val < deg3SymMasks.length := hM559.symm ▸ y.isLt
          have hmx : deg3SymMasks.getD x.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hx; simp [List.getD_eq_getElem?_getD, hx])
          have hmy : deg3SymMasks.getD y.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hy; simp [List.getD_eq_getElem?_getD, hy])
          have heq := congrArg maskOf hxy
          rw [maskOf_finsetOfMask hmx, maskOf_finsetOfMask hmy] at heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.getD_some] at heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hMnd).mp heq)⟩
      have hsub : ∑ k : Fin 559, (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * c559 k =
          ∑ S ∈ Finset.univ.map emb, (pairDefectMaskZ false (maskOf S) pt faceIdx : K) * Ctilde.coeff (sqExp S) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : k.val < deg3SymMasks.length := hM559.symm ▸ k.isLt
        have hmk : deg3SymMasks.getD k.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk])
        change (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * _ =
          (pairDefectMaskZ false (maskOf (finsetOfMask (deg3SymMasks.getD k.val 0))) pt faceIdx : K) * _
        rw [maskOf_finsetOfMask hmk]; rfl
      rw [hsub]
      refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hMcard k⟩
      · have hcard3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
        have hm7 : maskOf S = 7 := by
          obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard3
          have htri : ∀ a b c : Fin 16, a ≠ b → a ≠ c → b ≠ c →
              let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
              m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
            intro a b c hab hac hbc
            have hord : ∀ x y z : Fin 16, x < y → y < z →
                maskOf ({maskToV4 x.val, maskToV4 y.val, maskToV4 z.val} : Finset (Vertex 4)) =
                  (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val) := by decide +kernel
            -- Sort `(a, b, c)` in 6 cases:
            have hcase (x y z : Fin 16) (hxy : x < y) (hyz : y < z)
                (hset : ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4)) =
                  {maskToV4 x.val, maskToV4 y.val, maskToV4 z.val}) :
                let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
                m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
              dsimp only; rw [hset, hord x y z hxy hyz]; exact hcov_all x y z hxy hyz
            have hp := finset_triple_perm (maskToV4 a.val) (maskToV4 b.val) (maskToV4 c.val)
            rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;> rcases lt_or_gt_of_ne hac with h3 | h3
            · exact hcase a b c h1 h2 rfl
            · omega
            · exact hcase a c b h3 h2 hp.1
            · exact hcase c a b h3 h1 hp.2.2.2.1
            · exact hcase b a c h1 h3 hp.2.1
            · exact hcase b c a h2 h3 hp.2.2.1
            · omega
            · exact hcase c b a h2 h1 hp.2.2.2.2
          set bu := QuadricCert.vtxBit u; set bv := QuadricCert.vtxBit v; set bw := QuadricCert.vtxBit w
          have hne_b : bu ≠ bv ∧ bu ≠ bw ∧ bv ≠ bw :=
            ⟨fun h ↦ huv (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit v]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
             fun h ↦ huw (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
             fun h ↦ hvw (by rw [← maskToV4_vtxBit v, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h)⟩
          have hres := htri bu bv bw hne_b.1 hne_b.2.1 hne_b.2.2
          rw [maskToV4_vtxBit, maskToV4_vtxBit, maskToV4_vtxBit] at hres
          rcases hres with h7 | hsome
          · exact h7
          · exfalso; apply hnot
            rw [IdxTrie.get_build_spec hMlt hMnd _ (maskOf_lt_65536 _)] at hsome
            cases hf : (deg3SymMasks.zipIdx).find? (fun p ↦ p.1 == maskOf ({u, v, w} : Finset (Vertex 4))) with
            | none => rw [hf] at hsome; simp at hsome
            | some p =>
              have hmem := List.mem_of_find?_eq_some hf
              have hpred : p.1 = maskOf ({u, v, w} : Finset (Vertex 4)) := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == maskOf {u, v, w}) hf)
              obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
              rw [List.length_zipIdx] at hidx
              rw [List.getElem_zipIdx, Nat.zero_add] at heq
              refine Finset.mem_map.mpr ⟨⟨idx, hM559 ▸ hidx⟩, Finset.mem_univ _, ?_⟩
              change finsetOfMask (deg3SymMasks.getD idx 0) = {u, v, w}
              have hval : deg3SymMasks.getD idx 0 = maskOf ({u, v, w} : Finset (Vertex 4)) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
                    show deg3SymMasks[idx] = p.1 from congrArg Prod.fst heq, hpred]
              rw [hval, finsetOfMask_maskOf]
        have hS7 : S = {maskToV4 0, maskToV4 1, maskToV4 2} := by
          rw [← finsetOfMask_maskOf S, hm7]; decide +kernel
        rw [hS7, hCtilde_012, mul_zero]
    have hsym_tilde : symDefectPlus Ctilde (initOfPt pt) i = symDefectPlus Cplus (initOfPt pt) i := by
      unfold symDefectPlus Ctilde
      have ha : antiPoly (Cplus - C c012 * elemSym 3) = antiPoly Cplus - C c012 * antiPoly (elemSym 3) := by
        simp only [antiPoly, map_sub, map_mul, rename_C]
      rw [ha, pairDefectPlus_sub]
      have hsc : pairDefectPlus (C c012 * elemSym 3) (C c012 * antiPoly (elemSym 3)) (initOfPt pt) i =
          c012 * symDefectPlus (elemSym 3) (initOfPt pt) i := by
        unfold symDefectPlus pairDefectPlus; simp only [map_mul, eval_C]; ring
      rw [hsc, symDefectPlus_elemSym3_zero, mul_zero, sub_zero]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hC_sum, hsym_tilde]
    exact hsym _ _
  refine ⟨c012, ?_⟩
  have hCtilde0 : Ctilde = 0 := by
    rw [← hCtilde_hom]; unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard3
    have htri : ∀ a b c : Fin 16, a ≠ b → a ≠ c → b ≠ c →
        let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
        m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
      intro a b c hab hac hbc
      have hord : ∀ x y z : Fin 16, x < y → y < z →
          maskOf ({maskToV4 x.val, maskToV4 y.val, maskToV4 z.val} : Finset (Vertex 4)) =
            (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val) := by decide +kernel
      have hcase (x y z : Fin 16) (hxy : x < y) (hyz : y < z)
          (hset : ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4)) =
            {maskToV4 x.val, maskToV4 y.val, maskToV4 z.val}) :
          let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
          m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
        dsimp only; rw [hset, hord x y z hxy hyz]; exact hcov_all x y z hxy hyz
      have hp := finset_triple_perm (maskToV4 a.val) (maskToV4 b.val) (maskToV4 c.val)
      rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;> rcases lt_or_gt_of_ne hac with h3 | h3
      · exact hcase a b c h1 h2 rfl
      · omega
      · exact hcase a c b h3 h2 hp.1
      · exact hcase c a b h3 h1 hp.2.2.2.1
      · exact hcase b a c h1 h3 hp.2.1
      · exact hcase b c a h2 h3 hp.2.2.1
      · omega
      · exact hcase c b a h2 h1 hp.2.2.2.2
    set bu := QuadricCert.vtxBit u; set bv := QuadricCert.vtxBit v; set bw := QuadricCert.vtxBit w
    have hne_b : bu ≠ bv ∧ bu ≠ bw ∧ bv ≠ bw :=
      ⟨fun h ↦ huv (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit v]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
       fun h ↦ huw (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
       fun h ↦ hvw (by rw [← maskToV4_vtxBit v, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h)⟩
    have hres := htri bu bv bw hne_b.1 hne_b.2.1 hne_b.2.2
    rw [maskToV4_vtxBit, maskToV4_vtxBit, maskToV4_vtxBit] at hres
    rcases hres with h7 | hsome
    · have hS7 : ({u, v, w} : Finset (Vertex 4)) = {maskToV4 0, maskToV4 1, maskToV4 2} := by
        rw [← finsetOfMask_maskOf {u, v, w}, h7]; decide +kernel
      rw [hS7, hCtilde_012, map_zero, zero_mul]
    · rw [IdxTrie.get_build_spec hMlt hMnd _ (maskOf_lt_65536 _)] at hsome
      cases hf : (deg3SymMasks.zipIdx).find? (fun p ↦ p.1 == maskOf ({u, v, w} : Finset (Vertex 4))) with
      | none => rw [hf] at hsome; simp at hsome
      | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpred : p.1 = maskOf ({u, v, w} : Finset (Vertex 4)) := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == maskOf {u, v, w}) hf)
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
        rw [List.length_zipIdx] at hidx
        rw [List.getElem_zipIdx, Nat.zero_add] at heq
        have hc := hkill.1 ⟨idx, hM559 ▸ hidx⟩
        dsimp only [c559] at hc
        have hval : deg3SymMasks.getD idx 0 = maskOf ({u, v, w} : Finset (Vertex 4)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
              show deg3SymMasks[idx] = p.1 from congrArg Prod.fst heq, hpred]
        rw [hval, finsetOfMask_maskOf] at hc
        rw [hc, map_zero, zero_mul]
  exact sub_eq_zero.mp hCtilde0

theorem pair_cubic_span {K : Type*} [Field K] [CharZero K]
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 3 F = F) (hG : homogSqPart 3 G = G)
    (hdef : ∀ z i, pairDefectPlus F G z i = 0) :
    ∃ a b : K, F = C a * elemSym 3 + C b * maj2Lo := by
  have hGma : ∀ v, G.degreeOf v ≤ 1 := by
    rw [← hG]
    exact degreeOf_homogSqPart_le_one_ring 3 G
  have hanti : homogSqPart 3 (antiPoly G) = antiPoly G := by
    rw [homogSqPart_antiPoly hGma, hG]
  obtain ⟨hs, ha⟩ := (pairDefectPlus_eq_zero_iff_sym_anti F G).mp hdef
  obtain ⟨a, he⟩ := deg3_sym_span_elemSym (by rw [homogSqPart_add, hF, hanti]) hs
  obtain ⟨b, hb⟩ := deg3_anti_span_maj2 (by rw [homogSqPart_sub, hF, hanti]) ha
  refine ⟨a / 2, b / 2, ?_⟩
  have h2 : C (2 : K) * F = C a * elemSym 3 + C b * maj2Lo := by
    linear_combination (norm := (simp only [map_ofNat]; ring)) he + hb
  apply mul_left_cancel₀ (show C (2 : K) ≠ (0 : MvPolynomial (Vertex 4) K) by simp)
  rw [h2]
  simp only [mul_add, ← mul_assoc, ← map_mul,
    show (2 : K) * (a / 2) = a by ring, show (2 : K) * (b / 2) = b by ring]

end IntegrableSystems.BHCC.GlobalO1DiagCorner
