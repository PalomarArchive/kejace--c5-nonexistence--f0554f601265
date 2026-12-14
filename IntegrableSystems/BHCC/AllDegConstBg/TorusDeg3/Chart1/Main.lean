module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init0
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init1
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init2
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init3
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init4
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init5
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init6
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init7
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Init8
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step0
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step1
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step2
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step3
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step4
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step5
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step6
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step7
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step8
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step9
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step10
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step11
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step12
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step13
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step14
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step15
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step16
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step17
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step18
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step19
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step20
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step21
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step22
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step23
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step24
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step25
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step26
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step27
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step28
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step29
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step30
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step31
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step33
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step34
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Tri

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

private def allInitChunks : List (List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26)) := [initChunk0, initChunk1, initChunk2, initChunk3, initChunk4, initChunk5, initChunk6, initChunk7, initChunk8]
private def lowStepChunks : List (List BankStep) := [stepChunk0, stepChunk1, stepChunk2, stepChunk3, stepChunk4, stepChunk5, stepChunk6, stepChunk7, stepChunk8, stepChunk9, stepChunk10, stepChunk11, stepChunk12, stepChunk13, stepChunk14, stepChunk15, stepChunk16, stepChunk17, stepChunk18, stepChunk19, stepChunk20, stepChunk21, stepChunk22, stepChunk23, stepChunk24, stepChunk25, stepChunk26, stepChunk27, stepChunk28, stepChunk29, stepChunk30, stepChunk31]
private def highStepChunks : List (List BankStep) := [stepChunk33, stepChunk34]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem cov_init_ok :
    (allInitChunks.flatMap (·.map Prod.fst) == List.range 643) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem cov_low_ok :
    (lowStepChunks.flatMap (·.map BankStep.targetIdx) == (List.range (8175 - 643)).map (· + 643)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem cov_high_ok :
    (highStepChunks.flatMap (·.map BankStep.targetIdx) == (List.range (8274 - 8185)).map (· + 8185)) = true := by
  decide +kernel

theorem chart1_deg3_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0)
    (hne1 : r 1 ≠ 1) (hneneg1 : r 1 ≠ -1)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0) :
    homogSqPart 3 P = 0 := by
  have hguards := eval_deg3Guards_ne_zero (axis := 1) hr hne1 hneneg1
  have hinit_all : ∀ ch ∈ allInitChunks, checkInitChunk bank ch = true := by
    unfold allInitChunks
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact init0_ok
    · exact init1_ok
    · exact init2_ok
    · exact init3_ok
    · exact init4_ok
    · exact init5_ok
    · exact init6_ok
    · exact init7_ok
    · exact init8_ok
  have hlow_all : ∀ ch ∈ lowStepChunks, checkStepChunk bank (deg3Guards 1) ch = true := by
    unfold lowStepChunks
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step0_ok
    · exact step1_ok
    · exact step2_ok
    · exact step3_ok
    · exact step4_ok
    · exact step5_ok
    · exact step6_ok
    · exact step7_ok
    · exact step8_ok
    · exact step9_ok
    · exact step10_ok
    · exact step11_ok
    · exact step12_ok
    · exact step13_ok
    · exact step14_ok
    · exact step15_ok
    · exact step16_ok
    · exact step17_ok
    · exact step18_ok
    · exact step19_ok
    · exact step20_ok
    · exact step21_ok
    · exact step22_ok
    · exact step23_ok
    · exact step24_ok
    · exact step25_ok
    · exact step26_ok
    · exact step27_ok
    · exact step28_ok
    · exact step29_ok
    · exact step30_ok
    · exact step31_ok
  have hhigh_all : ∀ ch ∈ highStepChunks, checkStepChunk bank (deg3Guards 1) ch = true := by
    unfold highStepChunks
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · exact step33_ok
    · exact step34_ok
  have hinit_range : allInitChunks.flatMap (·.map Prod.fst) = List.range 643 :=
    beq_iff_eq.mp cov_init_ok
  have hlow_range : lowStepChunks.flatMap (·.map BankStep.targetIdx) =
      (List.range (8175 - 643)).map (· + 643) := beq_iff_eq.mp cov_low_ok
  have hhigh_range : highStepChunks.flatMap (·.map BankStep.targetIdx) =
      (List.range (8274 - 8185)).map (· + 8185) := beq_iff_eq.mp cov_high_ok
  have hbank_lt : ∀ idx, idx < 8274 →
      linEval (extR r) (extC (cubicCoeffs P)) (bank.get idx) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hlt
      by_cases hi : idx < 643
      · have hmem : idx ∈ allInitChunks.flatMap (·.map Prod.fst) := by
          rw [hinit_range]; exact List.mem_range.mpr hi
        rw [List.mem_flatMap] at hmem
        obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'
        obtain ⟨s, hs, rfl⟩ := hmem'
        have hok := List.all_eq_true.mp (hinit_all ch hch) s hs
        rw [← linEval_of_linBeq hok]
        exact linEval_deg3PolarRow_eq_zero hP hc h0 hg h2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      · by_cases hlo : idx < 8175
        · have hmem : idx ∈ lowStepChunks.flatMap (·.map BankStep.targetIdx) := by
            rw [hlow_range, List.mem_map]
            exact ⟨idx - 643, List.mem_range.mpr (by omega), by omega⟩
          rw [List.mem_flatMap] at hmem
          obtain ⟨ch, hch, hmem'⟩ := hmem
          rw [List.mem_map] at hmem'
          obtain ⟨s, hs, hs_eq⟩ := hmem'
          have hok := List.all_eq_true.mp (hlow_all ch hch) s hs
          rw [← hs_eq]
          exact linEval_bank_get_of_checkBankStep hguards
            (fun j hj ↦ ih j (by omega) (by omega)) hok
        · by_cases hmid : idx < 8185
          · exact step32_linEval_zero hguards
              (fun j hj ↦ ih j (by omega) (by omega)) idx (by omega) hmid
          · have hmem : idx ∈ highStepChunks.flatMap (·.map BankStep.targetIdx) := by
              rw [hhigh_range, List.mem_map]
              exact ⟨idx - 8185, List.mem_range.mpr (by omega), by omega⟩
            rw [List.mem_flatMap] at hmem
            obtain ⟨ch, hch, hmem'⟩ := hmem
            rw [List.mem_map] at hmem'
            obtain ⟨s, hs, hs_eq⟩ := hmem'
            have hok := List.all_eq_true.mp (hhigh_all ch hch) s hs
            rw [← hs_eq]
            exact linEval_bank_get_of_checkBankStep hguards
              (fun j hj ↦ ih j (by omega) (by omega)) hok
  have hbank_all : ∀ idx, linEval (extR r) (extC (cubicCoeffs P)) (bank.get idx) = 0 := by
    intro idx
    by_cases hlt : idx < 8274
    · exact hbank_lt idx hlt
    · have hge : ∀ j, j ≥ 8274 → bank.get j = [] := by
        intro j hj
        unfold NodeBank.get bank
        by_cases hsh : j >>> 9 < 17
        · have h16 : j >>> 9 = 16 := by omega
          have hand : j &&& 511 = j % 512 := by
            rw [show (511 : ℕ) = 2 ^ 9 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hslot : j &&& 511 ≥ 82 := by
            have : (j >>> 9) * 512 + (j &&& 511) = j := by
              rw [Nat.shiftRight_eq_div_pow, hand]
              omega
            omega
          have hslot_lt : j &&& 511 < 512 := by
            rw [hand]; exact Nat.mod_lt _ (by decide)
          rw [h16]
          have hall_empty : ∀ s : Fin 512, s.val ≥ 82 →
              IntegrableSystems.BHCC.QuadricCert.Torus.RowTrie.get shardDepth shard16 s.val = [] := by
            decide +kernel
          exact hall_empty ⟨j &&& 511, hslot_lt⟩ hslot
        · have hnone : [shard0, shard1, shard2, shard3, shard4, shard5, shard6, shard7, shard8, shard9, shard10, shard11, shard12, shard13, shard14, shard15, shard16].getD (j >>> 9) .empty = .empty := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
          rw [hnone]; rfl
      rw [hge idx (by omega)]; rfl
  have hzero_all : ∀ k : Fin 560, cubicCoeffs P k = 0 := by
    have hz := eq_zero_of_checkTriangular hguards hbank_all tri_ok
    intro k
    simpa [extC, k.isLt] using hz k
  rw [homogSqPart_three_eq_sum_triples]
  refine Finset.sum_eq_zero fun k _ ↦ by rw [hzero_all k, map_zero, zero_mul]

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
