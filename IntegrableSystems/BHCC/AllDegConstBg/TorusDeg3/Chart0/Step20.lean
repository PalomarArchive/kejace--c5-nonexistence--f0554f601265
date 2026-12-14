module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step20_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step20_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step20_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step20_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step20_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step20_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step20_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def stepChunk20 : List BankStep := [
  .comb 6901 [(6846,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0]),(6800,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 4 1 3 2 3 3 3),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 4 1 2 2 4 3 3),_p_Chart0_Step20_tP 2 (_p_Chart0_Step20_m4 0 2 1 4 2 2 3 3),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 2 1 3 2 3 3 3),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 2 1 3 2 2 3 4),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 2 1 2 2 4 3 3),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 2 1 2 2 3 3 4),_p_Chart0_Step20_tN 1 (_p_Chart0_Step20_m3 0 2 1 2 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m3 0 2 1 1 3 2)])],
  .comb 6902 [(6847,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0]),(6800,[_p_Chart0_Step20_tP 2 (_p_Chart0_Step20_m3 0 2 1 1 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m3 0 2 2 1 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 0 2 3 2)])],
  .comb 6903 [(6848,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0]),(6800,[_p_Chart0_Step20_tN 1 (_p_Chart0_Step20_m3 0 2 1 2 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m3 0 2 1 1 3 2)])],
  .comb 6904 [(6849,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0]),(6800,[_p_Chart0_Step20_tN 1 (_p_Chart0_Step20_m2 0 2 1 2),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m3 0 2 1 1 2 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m3 0 2 1 1 3 1)])],
  .comb 6905 [(6870,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 0 1 1 1)]),(6800,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m3 0 4 2 1 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m2 2 1 3 1)])],
  .comb 6906 [(6871,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 0 1)]),(6800,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 3 1)])],
  .comb 6907 [(6872,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 1 1)]),(6800,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 4 1 2 2 3 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 4 1 1 2 4 3 1),_p_Chart0_Step20_tP 2 (_p_Chart0_Step20_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m1 0 2)])],
  .comb 6908 [(6904,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 3 1)]),(6906,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m2 0 1 1 1)])],
  .comb 6909 [(6907,[_p_Chart0_Step20_tP 1 _p_Chart0_Step20_m0]),(6897,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0])],
  .divGuard 6910 6909 0,
  .divGuard 6911 6910 0,
  .divGuard 6912 6911 0,
  .divGuard 6913 6912 1,
  .divGuard 6914 6913 2,
  .divGuard 6915 6914 2,
  .divGuard 6916 6915 2,
  .divGuard 6917 6916 4,
  .divGuard 6918 6917 5,
  .comb 6919 [(6891,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 2 1)]),(6899,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m1 0 1)])],
  .comb 6920 [(6875,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0]),(6899,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m1 0 1)])],
  .comb 6921 [(6885,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 2 1)]),(6899,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 0 1 1 1)])],
  .comb 6922 [(6895,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 2 1)]),(6899,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m1 0 1)])],
  .comb 6923 [(6887,[_p_Chart0_Step20_tN 0 _p_Chart0_Step20_m0]),(6903,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 0 1 2 2),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m3 0 1 2 1 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 2 2 3 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m2 2 1 3 2)])],
  .divGuard 6924 6923 0,
  .divGuard 6925 6924 0,
  .divGuard 6926 6925 0,
  .comb 6927 [(6888,[_p_Chart0_Step20_tP 1 _p_Chart0_Step20_m0]),(6896,[_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m2 1 1 2 1),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m1 2 2),_p_Chart0_Step20_tP 1 (_p_Chart0_Step20_m2 2 1 3 1)])],
  .comb 6928 [(6873,[_p_Chart0_Step20_tP 1 _p_Chart0_Step20_m0]),(6896,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 3 1)])],
  .comb 6929 [(6874,[_p_Chart0_Step20_tP 1 _p_Chart0_Step20_m0]),(6896,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 1 1 2 2)])],
  .comb 6930 [(6920,[_p_Chart0_Step20_tP 1 _p_Chart0_Step20_m0]),(6896,[_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 1 1 2 3),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 1 1 2 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 2 4),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m2 2 3 3 1),_p_Chart0_Step20_tN 0 (_p_Chart0_Step20_m1 2 2)])]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem step20_ok : checkStepChunk bank (deg3Guards 0) stepChunk20 = true := by
  decide +kernel

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
