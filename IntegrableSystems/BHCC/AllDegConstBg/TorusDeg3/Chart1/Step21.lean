module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step21_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step21_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step21_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step21_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step21_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step21_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step21_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step21_sub0 : List BankStep := [
  .comb 7649 [(7625,[_p_Chart1_Step21_tP 1 _p_Chart1_Step21_m0]),(7614,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 3 1 3 2 2),_p_Chart1_Step21_tN 3 (_p_Chart1_Step21_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 3 1 1 2 4),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m2 0 3 2 3),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 2 1 4 2 2),_p_Chart1_Step21_tP 4 (_p_Chart1_Step21_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 1 2 2 4),_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m3 0 2 1 1 2 3)])],
  .comb 7650 [(7632,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 1)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m2 0 1 2 1)])],
  .comb 7651 [(7634,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 3)]),(7614,[_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 1 1 2 3),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m4 0 2 1 1 2 1 3 4),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m3 0 2 1 1 3 1),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m3 0 2 2 4 3 2),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 0 2 2 4),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 2 3 3 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 2 2 3 4),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 2 2 1 3 1)])],
  .comb 7652 [(7633,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 1)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step21_sub0 = true := by decide +kernel

def _p_Chart1_Step21_sub1 : List BankStep := [
  .comb 7653 [(7635,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 1)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m2 0 2 2 1)])],
  .comb 7654 [(7629,[_p_Chart1_Step21_tP 1 _p_Chart1_Step21_m0]),(7614,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 1 1 2 2 2),_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m3 0 1 1 1 2 3),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 0 1 2 4)])],
  .comb 7655 [(7630,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 1)]),(7614,[_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m2 1 3 2 2),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m2 1 2 2 3)])],
  .comb 7656 [(7631,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 1 2 3 2)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m1 2 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step21_sub1 = true := by decide +kernel

def _p_Chart1_Step21_sub2 : List BankStep := [
  .comb 7657 [(7636,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 1 1 3 1)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 2 2 2 3 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 1 1 2 2 2),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 1 1 1 2 3)])],
  .comb 7658 [(7637,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 2)]),(7614,[_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m3 1 5 2 1 3 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 1 4 2 2 3 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m1 2 1)])],
  .comb 7659 [(7642,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 3 1)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 3 1 1 2 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m2 0 3 2 2),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 2 1 2 2 1),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m3 0 2 1 1 2 2),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m2 0 2 2 3)])],
  .comb 7660 [(7639,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 1 1 3 1)]),(7614,[_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 2 1 1 2 1),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m2 0 2 2 2),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 1 1 3 2 2),_p_Chart1_Step21_tP 2 (_p_Chart1_Step21_m3 0 1 1 2 2 3),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m3 0 1 1 2 2 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 1 1 1 2 4),_p_Chart1_Step21_tN 0 (_p_Chart1_Step21_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step21_sub2 = true := by decide +kernel

def _p_Chart1_Step21_sub3 : List BankStep := [
  .comb 7661 [(7644,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 1 1 3 3)]),(7614,[_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 1 1 2 4),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m4 0 2 1 1 2 2 3 4),_p_Chart1_Step21_tN 1 (_p_Chart1_Step21_m3 0 2 2 5 3 2),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 0 2 2 5),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 2 4 3 1),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m3 0 2 2 3 3 4)])],
  .comb 7662 [(7485,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 1 2 3 2)]),(7614,[_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m2 1 1 2 3),_p_Chart1_Step21_tP 1 (_p_Chart1_Step21_m1 2 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step21_sub3 = true := by decide +kernel

def stepChunk21 : List BankStep := _p_Chart1_Step21_sub0 ++ _p_Chart1_Step21_sub1 ++ _p_Chart1_Step21_sub2 ++ _p_Chart1_Step21_sub3

theorem step21_ok : checkStepChunk bank (deg3Guards 1) stepChunk21 = true := by
  unfold stepChunk21 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
