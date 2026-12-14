module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_0
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_1
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_2
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_3
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_4
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_5
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_6
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_7
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8175_8
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_0
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_1
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_2
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_3
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_4
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_5
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_6
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_7
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_8
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_9
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Step32_8177_10

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open CubeType.TropicalCross CubeType.JetCert
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sum_8175_ok : linBeq (linSum 16 [part_8175_0, part_8175_1, part_8175_2, part_8175_3, part_8175_4, part_8175_5, part_8175_6, part_8175_7, part_8175_8]) (bank.get 8175) = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sum_8177_ok : linBeq (linSum 16 [part_8177_0, part_8177_1, part_8177_2, part_8177_3, part_8177_4, part_8177_5, part_8177_6, part_8177_7, part_8177_8, part_8177_9, part_8177_10]) (bank.get 8177) = true := by decide +kernel

private def step8176 : BankStep := .divInt 8176 8175 (224839890503052905254073760000)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 16000000 in
private theorem step8176_ok : checkBankStep bank (deg3Guards 1) step8176 = true := by decide +kernel

private def steps8178 : List BankStep := [
  .divInt 8178 8177 (4938226334024403174949139587656376320000),
  .divGuard 8179 8178 0,
  .divGuard 8180 8179 1,
  .divGuard 8181 8180 2,
  .divGuard 8182 8181 3,
  .divGuard 8183 8182 4,
  .divGuard 8184 8183 5
]
set_option maxRecDepth 262144 in
set_option maxHeartbeats 16000000 in
private theorem steps8178_ok : checkStepChunk bank (deg3Guards 1) steps8178 = true := by decide +kernel

theorem step32_linEval_zero {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} (hguards : ∀ g ∈ deg3Guards 1, FPoly.eval g c ≠ 0)
    (hprev : ∀ j < 8175, linEval c h (bank.get j) = 0) :
    ∀ idx, 8175 ≤ idx → idx < 8185 → linEval c h (bank.get idx) = 0 := by
  have h8175 : linEval c h (bank.get 8175) = 0 := by
    rw [← linEval_of_linBeq sum_8175_ok c h, linEval_linSum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      part_8175_0_zero hprev, part_8175_1_zero hprev, part_8175_2_zero hprev, part_8175_3_zero hprev, part_8175_4_zero hprev, part_8175_5_zero hprev, part_8175_6_zero hprev, part_8175_7_zero hprev, part_8175_8_zero hprev]
  have hlt8176 : ∀ j < 8176, linEval c h (bank.get j) = 0 := fun j hj ↦ by
    by_cases h1 : j < 8175
    · exact hprev j h1
    · have : j = 8175 := by omega
      subst this; exact h8175
  have h8176 : linEval c h (bank.get 8176) = 0 :=
    linEval_bank_get_of_checkBankStep hguards (s := step8176) hlt8176 step8176_ok
  have hlt8177 : ∀ j < 8177, linEval c h (bank.get j) = 0 := fun j hj ↦ by
    by_cases h1 : j < 8176
    · exact hlt8176 j h1
    · have : j = 8176 := by omega
      subst this; exact h8176
  have h8177 : linEval c h (bank.get 8177) = 0 := by
    rw [← linEval_of_linBeq sum_8177_ok c h, linEval_linSum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      part_8177_0_zero hlt8177, part_8177_1_zero hlt8177, part_8177_2_zero hlt8177, part_8177_3_zero hlt8177, part_8177_4_zero hlt8177, part_8177_5_zero hlt8177, part_8177_6_zero hlt8177, part_8177_7_zero hlt8177, part_8177_8_zero hlt8177, part_8177_9_zero hlt8177, part_8177_10_zero hlt8177]
  have hlt8178 : ∀ j < 8178, linEval c h (bank.get j) = 0 := fun j hj ↦ by
    by_cases h1 : j < 8177
    · exact hlt8177 j h1
    · have : j = 8177 := by omega
      subst this; exact h8177
  have hstep_ok : ∀ s ∈ steps8178, checkBankStep bank (deg3Guards 1) s = true :=
    List.all_eq_true.mp steps8178_ok
  have hlt8185 : ∀ idx, idx < 8185 → linEval c h (bank.get idx) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hlt
      by_cases h0 : idx < 8178
      · exact hlt8178 idx h0
      · have hmem : ∃ s ∈ steps8178, s.targetIdx = idx := by
          have : idx = 8178 ∨ idx = 8179 ∨ idx = 8180 ∨ idx = 8181 ∨ idx = 8182 ∨ idx = 8183 ∨ idx = 8184 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨.divInt 8178 8177 (4938226334024403174949139587656376320000), by simp [steps8178], rfl⟩
          · exact ⟨.divGuard 8179 8178 0, by simp [steps8178], rfl⟩
          · exact ⟨.divGuard 8180 8179 1, by simp [steps8178], rfl⟩
          · exact ⟨.divGuard 8181 8180 2, by simp [steps8178], rfl⟩
          · exact ⟨.divGuard 8182 8181 3, by simp [steps8178], rfl⟩
          · exact ⟨.divGuard 8183 8182 4, by simp [steps8178], rfl⟩
          · exact ⟨.divGuard 8184 8183 5, by simp [steps8178], rfl⟩
        obtain ⟨s, hs, hseq⟩ := hmem
        rw [← hseq]
        exact linEval_bank_get_of_checkBankStep hguards (fun j hj ↦ ih j (by omega) (by omega)) (hstep_ok s hs)
  intro idx _ hlt
  exact hlt8185 idx hlt

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
