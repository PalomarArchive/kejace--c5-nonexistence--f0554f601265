module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step21_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step21_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step21_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step21_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
private abbrev m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step21_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step21_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def stepChunk21 : List BankStep := [
  .comb 6931 [(6919,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m2 0 1 2 1),_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m2 1 1 2 3),_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m1 2 4),_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m2 2 3 3 1)])],
  .comb 6932 [(6886,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m2 1 2 2 2),_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m3 1 2 2 1 3 1),_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m2 1 1 2 3),_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m3 1 1 2 2 3 1)])],
  .comb 6933 [(6877,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m2 2 2 3 1)])],
  .comb 6934 [(6922,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m1 2 2)])],
  .comb 6935 [(6901,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m2 1 1 2 1)])],
  .divGuard 6936 6935 3,
  .comb 6937 [(6882,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m1 1 1)])],
  .divGuard 6938 6937 3,
  .comb 6939 [(6921,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6896,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m2 1 1 2 2)])],
  .comb 6940 [(6930,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6928,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m1 2 3)])],
  .comb 6941 [(6931,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6928,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m1 2 3)])],
  .comb 6942 [(6933,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6928,[_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m1 2 2)])],
  .comb 6943 [(6927,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6928,[_p_Chart0_Step21_tP 1 (_p_Chart0_Step21_m1 2 1)])],
  .comb 6944 [(6929,[_p_Chart0_Step21_tP 1 _p_Chart0_Step21_m0]),(6936,[_p_Chart0_Step21_tN 0 (_p_Chart0_Step21_m2 2 1 3 1)])],
  .divGuard 6945 6944 1
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem step21_ok : checkStepChunk bank (deg3Guards 0) stepChunk21 = true := by
  decide +kernel

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
