module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step22_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step22_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step22_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step22_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step22_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step22_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step22_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step22_sub0 : List BankStep := [
  .comb 7663 [(7486,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 1 2 3 2)]),(7614,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 0 1 1 1),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 0 1 2 1)])],
  .comb 7664 [(7615,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m1 3 1)]),(7614,[_p_Chart1_Step22_tN 1 (_p_Chart1_Step22_m3 0 2 1 3 2 2),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m3 0 2 1 2 2 3),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 0 2 2 1)])],
  .comb 7665 [(7621,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m1 3 2)]),(7614,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step22_tP 2 (_p_Chart1_Step22_m3 0 2 1 1 3 2),_p_Chart1_Step22_tN 1 (_p_Chart1_Step22_m3 0 2 2 3 3 2),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 0 2 2 3),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m3 0 2 2 2 3 1),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m3 0 2 2 1 3 4)])],
  .comb 7666 [(7622,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 1 3 3 2)]),(7614,[_p_Chart1_Step22_tN 2 (_p_Chart1_Step22_m3 0 1 1 2 2 1),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step22_sub0 = true := by decide +kernel

def _p_Chart1_Step22_sub1 : List BankStep := [
  .comb 7667 [(7623,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 1 2 3 2)]),(7614,[_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m3 0 1 1 2 2 3),_p_Chart1_Step22_tP 2 (_p_Chart1_Step22_m3 0 1 1 1 2 4),_p_Chart1_Step22_tN 1 (_p_Chart1_Step22_m3 0 1 1 1 2 2),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m2 0 1 2 5),_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m2 0 1 2 3)])],
  .comb 7668 [(7667,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m3 0 1 1 1 2 3),_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m2 0 1 2 4)])],
  .comb 7669 [(7662,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m1 2 3)])],
  .comb 7670 [(7663,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step22_sub1 = true := by decide +kernel

def _p_Chart1_Step22_sub2 : List BankStep := [
  .comb 7671 [(7649,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m3 0 3 1 2 2 2),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m3 0 3 1 1 2 3),_p_Chart1_Step22_tP 1 (_p_Chart1_Step22_m3 0 2 1 3 2 2),_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m3 0 2 1 2 2 3)])],
  .comb 7672 [(7654,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m3 0 1 1 1 2 2),_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m2 0 1 2 3)])],
  .comb 7673 [(7657,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m3 0 1 1 1 2 2)])],
  .comb 7674 [(7646,[_p_Chart1_Step22_tP 1 _p_Chart1_Step22_m0]),(7652,[_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m1 1 1),_p_Chart1_Step22_tN 0 (_p_Chart1_Step22_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step22_sub2 = true := by decide +kernel

def stepChunk22 : List BankStep := _p_Chart1_Step22_sub0 ++ _p_Chart1_Step22_sub1 ++ _p_Chart1_Step22_sub2

theorem step22_ok : checkStepChunk bank (deg3Guards 1) stepChunk22 = true := by
  unfold stepChunk22 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
