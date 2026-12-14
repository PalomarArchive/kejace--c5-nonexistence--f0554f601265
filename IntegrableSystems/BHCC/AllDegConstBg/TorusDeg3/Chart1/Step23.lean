module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step23_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step23_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step23_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step23_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
private abbrev m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step23_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step23_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step23_sub0 : List BankStep := [
  .comb 7675 [(7660,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7652,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m2 0 2 2 1),_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m3 0 1 1 2 2 2),_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m3 0 1 1 1 2 3)])],
  .comb 7676 [(7659,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7652,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m2 0 3 2 1),_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m3 0 2 1 1 2 1),_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m2 0 2 2 2)])],
  .comb 7677 [(7665,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7652,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m3 0 2 2 1 3 1)])],
  .comb 7678 [(7666,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7652,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m3 0 1 1 1 2 1),_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step23_sub0 = true := by decide +kernel

def _p_Chart1_Step23_sub1 : List BankStep := [
  .comb 7679 [(7676,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7670,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m2 0 2 2 1)])],
  .comb 7680 [(7669,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m1 1 1)]),(7674,[_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m1 2 3)])],
  .comb 7681 [(7668,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7674,[_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m2 0 1 2 3)])],
  .comb 7682 [(7671,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7674,[_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m3 0 3 1 1 2 2),_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m2 0 3 2 3),_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m3 0 2 1 2 2 2),_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m3 0 2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step23_sub1 = true := by decide +kernel

def _p_Chart1_Step23_sub2 : List BankStep := [
  .comb 7683 [(7672,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7674,[_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m2 0 1 2 2)])],
  .comb 7684 [(7675,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7674,[_p_Chart1_Step23_tN 0 (_p_Chart1_Step23_m3 0 1 1 1 2 2)])],
  .comb 7685 [(7679,[_p_Chart1_Step23_tP 1 _p_Chart1_Step23_m0]),(7674,[_p_Chart1_Step23_tP 1 (_p_Chart1_Step23_m2 0 2 2 1)])],
  .divGuard 7686 7685 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step23_sub2 = true := by decide +kernel

def stepChunk23 : List BankStep := _p_Chart1_Step23_sub0 ++ _p_Chart1_Step23_sub1 ++ _p_Chart1_Step23_sub2

theorem step23_ok : checkStepChunk bank (deg3Guards 1) stepChunk23 = true := by
  unfold stepChunk23 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
