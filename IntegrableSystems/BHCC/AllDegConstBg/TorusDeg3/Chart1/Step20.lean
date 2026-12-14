module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

private abbrev m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step20_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step20_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step20_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step20_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step20_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step20_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step20_sub0 : List BankStep := [
  .comb 7630 [(7606,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 3)]),(7610,[_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 0 2 2 3),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 7 2 2 3 2),_p_Chart1_Step20_tP 5 (_p_Chart1_Step20_m3 1 6 2 3 3 2),_p_Chart1_Step20_tN 3 (_p_Chart1_Step20_m3 1 5 2 4 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 4 2 5 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 1 4 2 1)])],
  .comb 7631 [(7586,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 1)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 2 2 1 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 1 2 3 2),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 1 2 2 3 1),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 1 2 1 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 3 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 2 3 2)])],
  .comb 7632 [(7581,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 3)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 0 1 2 1)])],
  .comb 7633 [(7585,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 4)]),(7610,[_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m2 1 5 3 2),_p_Chart1_Step20_tN 3 (_p_Chart1_Step20_m3 1 4 2 1 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 1 4 3 3),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m3 1 3 2 2 3 2),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 3 2 1 3 3),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 2 2 2 3 3),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step20_sub0 = true := by decide +kernel

def _p_Chart1_Step20_sub1 : List BankStep := [
  .comb 7634 [(7587,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 1 1 3)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 6 2 2 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 2 1 5 2 3),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 5 2 2 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 5 2 1 3 4),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m3 0 2 1 5 3 1),_p_Chart1_Step20_tN 2 (_p_Chart1_Step20_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 0 2 1 4 2 4),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step20_tN 2 (_p_Chart1_Step20_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 0 2 1 3 2 5),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 3 2 4 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m4 0 2 1 2 2 6 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 2 1 2 2 6),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 2 2 5 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 2 2 4 3 4),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m1 0 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 4 2 1 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 1 3 2 2 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 1 2 2 3 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 1 2 4 3 1)])],
  .comb 7635 [(7588,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 1 1 2)]),(7610,[_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 1 2 3 1),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m3 1 1 2 1 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 2 2 3 1)])],
  .comb 7636 [(7612,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 1 1 2)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 2 2 1 3 1),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 1 2 2 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 3 3 1)])],
  .comb 7637 [(7607,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 2)]),(7610,[_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 2 2 3 3 1),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m4 0 1 1 8 2 1 3 2),_p_Chart1_Step20_tP 5 (_p_Chart1_Step20_m4 0 1 1 7 2 2 3 2),_p_Chart1_Step20_tN 3 (_p_Chart1_Step20_m4 0 1 1 6 2 3 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 9 2 1 3 2),_p_Chart1_Step20_tP 5 (_p_Chart1_Step20_m3 1 8 2 2 3 2),_p_Chart1_Step20_tN 3 (_p_Chart1_Step20_m3 1 7 2 3 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 6 2 4 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 4 2 1 3 1),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m3 1 3 2 2 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 2 2 3 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step20_sub1 = true := by decide +kernel

def _p_Chart1_Step20_sub2 : List BankStep := [
  .comb 7638 [(7608,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 1 1 2)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 2 1 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step20_tN 2 (_p_Chart1_Step20_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 1 1 2 2 5 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 1 2 2 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 1 1 2 2 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 2 3 2)])],
  .divGuard 7639 7638 2,
  .comb 7640 [(7609,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 1 1 2)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 0 2 1 2 2 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 0 2 1 2 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 4 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 3 3 2)])],
  .divGuard 7641 7640 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step20_sub2 = true := by decide +kernel

def _p_Chart1_Step20_sub3 : List BankStep := [
  .divGuard 7642 7641 2,
  .comb 7643 [(7611,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 0 1 1 2)]),(7610,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 5 2 4 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 2 1 4 2 5),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step20_tN 2 (_p_Chart1_Step20_m4 0 2 1 3 2 6 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 0 2 1 3 2 6),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 3 2 4 3 4),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 2 2 7 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 0 2 1 2 2 7),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 2 2 6 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 2 2 5 3 4),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m4 0 2 1 1 2 8 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 2 1 1 2 8),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 1 2 7 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m4 0 2 1 1 2 6 3 4),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m4 0 2 1 1 2 6 3 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 0 2 1 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 0 2 2 7 3 2),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m3 1 3 2 3 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 1 2 2 4 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m3 1 1 2 5 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 6 3 1)])],
  .divGuard 7644 7643 2,
  .comb 7645 [(7616,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 3 1)]),(7614,[_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m2 1 3 2 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 1 2 2 2),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step20_sub3 = true := by decide +kernel

def _p_Chart1_Step20_sub4 : List BankStep := [
  .comb 7646 [(7617,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 3 2)]),(7614,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 2),_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m2 1 1 2 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 2 2)])],
  .comb 7647 [(7627,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m1 1 2)]),(7614,[_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m2 1 1 3 1),_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 2 1 3 1),_p_Chart1_Step20_tN 0 (_p_Chart1_Step20_m1 3 2)])],
  .comb 7648 [(7624,[_p_Chart1_Step20_tP 1 (_p_Chart1_Step20_m2 1 2 3 2)]),(7614,[_p_Chart1_Step20_tP 2 (_p_Chart1_Step20_m1 2 1),_p_Chart1_Step20_tN 1 (_p_Chart1_Step20_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step20_sub4 = true := by decide +kernel

def stepChunk20 : List BankStep := _p_Chart1_Step20_sub0 ++ _p_Chart1_Step20_sub1 ++ _p_Chart1_Step20_sub2 ++ _p_Chart1_Step20_sub3 ++ _p_Chart1_Step20_sub4

theorem step20_ok : checkStepChunk bank (deg3Guards 1) stepChunk20 = true := by
  unfold stepChunk20 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
