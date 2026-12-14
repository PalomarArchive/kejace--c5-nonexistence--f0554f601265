module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step17_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step17_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step17_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step17_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step17_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step17_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step17_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step17_sub0 : List BankStep := [
  .comb 7057 [(6780,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 1)])],
  .divGuard 7058 7057 1,
  .comb 7059 [(6814,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7060 [(4535,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub0 = true := by decide +kernel

def _p_Chart1_Step17_sub1 : List BankStep := [
  .divGuard 7061 7060 1,
  .comb 7062 [(4538,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)])],
  .comb 7063 [(6825,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7064 [(6827,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub1 = true := by decide +kernel

def _p_Chart1_Step17_sub2 : List BankStep := [
  .comb 7065 [(6786,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7066 [(6833,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(3313,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 2 3 1)])],
  .divGuard 7067 7066 1,
  .comb 7068 [(5849,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub2 = true := by decide +kernel

def _p_Chart1_Step17_sub3 : List BankStep := [
  .comb 7069 [(5505,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m1 0 1)])],
  .divGuard 7070 7069 1,
  .comb 7071 [(5490,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 0 1)])],
  .divGuard 7072 7071 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub3 = true := by decide +kernel

def _p_Chart1_Step17_sub4 : List BankStep := [
  .comb 7073 [(7045,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2)])],
  .comb 7074 [(7046,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1)])],
  .comb 7075 [(6832,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1)])],
  .comb 7076 [(5896,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub4 = true := by decide +kernel

def _p_Chart1_Step17_sub5 : List BankStep := [
  .comb 7077 [(7035,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 1 1)])],
  .comb 7078 [(6841,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(2302,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1)])],
  .comb 7079 [(7039,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 2 1)])],
  .divGuard 7080 7079 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub5 = true := by decide +kernel

def _p_Chart1_Step17_sub6 : List BankStep := [
  .comb 7081 [(6964,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 3)])],
  .comb 7082 [(7068,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 2 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 2 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 2 2)])],
  .comb 7083 [(7044,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)])],
  .comb 7084 [(7076,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub6 = true := by decide +kernel

def _p_Chart1_Step17_sub7 : List BankStep := [
  .comb 7085 [(7075,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 2 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 1)])],
  .comb 7086 [(6965,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7087 [(6970,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7088 [(7073,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub7 = true := by decide +kernel

def _p_Chart1_Step17_sub8 : List BankStep := [
  .comb 7089 [(7074,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 2 2)])],
  .comb 7090 [(7048,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 3)])],
  .comb 7091 [(7033,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2)])],
  .comb 7092 [(7078,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7070,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 2 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub8 = true := by decide +kernel

def _p_Chart1_Step17_sub9 : List BankStep := [
  .comb 7093 [(7083,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7080,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 1 3 1)])],
  .comb 7094 [(6896,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7080,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 2 1)])],
  .comb 7095 [(7090,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7080,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 1)])],
  .comb 7096 [(6829,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7080,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub9 = true := by decide +kernel

def _p_Chart1_Step17_sub10 : List BankStep := [
  .comb 7097 [(7036,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7080,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 2 1)])],
  .comb 7098 [(3559,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 1)])],
  .divGuard 7099 7098 1,
  .comb 7100 [(3564,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 1)]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 1 1 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub10 = true := by decide +kernel

def _p_Chart1_Step17_sub11 : List BankStep := [
  .divGuard 7101 7100 2,
  .comb 7102 [(3566,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)])],
  .comb 7103 [(3556,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m1 1 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m1 2 1)])],
  .comb 7104 [(7025,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub11 = true := by decide +kernel

def _p_Chart1_Step17_sub12 : List BankStep := [
  .comb 7105 [(7026,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 2 3 1)])],
  .comb 7106 [(7028,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 4)])],
  .comb 7107 [(7031,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 2 3 2)])],
  .comb 7108 [(7032,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub12 = true := by decide +kernel

def _p_Chart1_Step17_sub13 : List BankStep := [
  .divGuard 7109 7108 1,
  .comb 7110 [(4415,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 2 1)])],
  .comb 7111 [(7091,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1)])],
  .comb 7112 [(5673,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 1)]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub13 = true := by decide +kernel

def _p_Chart1_Step17_sub14 : List BankStep := [
  .comb 7113 [(7077,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 1)])],
  .comb 7114 [(7037,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 0 1 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 3 1)])],
  .comb 7115 [(7038,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 4 3 1)])],
  .comb 7116 [(7040,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub14 = true := by decide +kernel

def _p_Chart1_Step17_sub15 : List BankStep := [
  .comb 7117 [(7043,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2)])],
  .comb 7118 [(7093,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 2 3 1)])],
  .comb 7119 [(7047,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 1 2 1)])],
  .comb 7120 [(7095,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2908,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 4 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 4 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub15 = true := by decide +kernel

def _p_Chart1_Step17_sub16 : List BankStep := [
  .comb 7121 [(3619,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 0 1)]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 1)])],
  .comb 7122 [(3620,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 0 1)]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 2)])],
  .divGuard 7123 7122 3,
  .comb 7124 [(3623,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub16 = true := by decide +kernel

def _p_Chart1_Step17_sub17 : List BankStep := [
  .comb 7125 [(7104,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 3)])],
  .comb 7126 [(6775,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 3 3 1)])],
  .comb 7127 [(7105,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 2 3 2)])],
  .comb 7128 [(6777,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub17 = true := by decide +kernel

def _p_Chart1_Step17_sub18 : List BankStep := [
  .comb 7129 [(6778,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 1 3 1)])],
  .comb 7130 [(6779,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 3 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0])],
  .comb 7131 [(7058,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 2)])],
  .comb 7132 [(6781,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub18 = true := by decide +kernel

def _p_Chart1_Step17_sub19 : List BankStep := [
  .comb 7133 [(6782,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 3)])],
  .comb 7134 [(6785,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 2)])],
  .comb 7135 [(6787,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 2 3 2)])],
  .comb 7136 [(6788,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub19 = true := by decide +kernel

def _p_Chart1_Step17_sub20 : List BankStep := [
  .comb 7137 [(6789,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7138 [(6790,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 3 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 2 1 3 1)])],
  .divGuard 7139 7138 0,
  .comb 7140 [(6791,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub20 = true := by decide +kernel

def _p_Chart1_Step17_sub21 : List BankStep := [
  .divGuard 7141 7140 0,
  .comb 7142 [(6792,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m1 3 1)])],
  .divGuard 7143 7142 0,
  .comb 7144 [(6793,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub21 = true := by decide +kernel

def _p_Chart1_Step17_sub22 : List BankStep := [
  .divGuard 7145 7144 1,
  .comb 7146 [(6794,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2)])],
  .comb 7147 [(6795,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 1 3 1)])],
  .comb 7148 [(6796,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 1 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub22 = true := by decide +kernel

def _p_Chart1_Step17_sub23 : List BankStep := [
  .comb 7149 [(6799,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m1 2 1)])],
  .divGuard 7150 7149 0,
  .comb 7151 [(6801,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m1 3 1)])],
  .divGuard 7152 7151 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub23 = true := by decide +kernel

def _p_Chart1_Step17_sub24 : List BankStep := [
  .divGuard 7153 7152 4,
  .divGuard 7154 7153 5,
  .comb 7155 [(6802,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7156 [(6803,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub24 = true := by decide +kernel

def _p_Chart1_Step17_sub25 : List BankStep := [
  .comb 7157 [(7053,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 1)])],
  .comb 7158 [(6996,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 3)])],
  .comb 7159 [(7056,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 2)])],
  .comb 7160 [(7002,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub25 = true := by decide +kernel

def _p_Chart1_Step17_sub26 : List BankStep := [
  .comb 7161 [(6808,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7162 [(6809,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 1)])],
  .comb 7163 [(6810,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 1 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 2 1 3 1)])],
  .comb 7164 [(6811,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub26 = true := by decide +kernel

def _p_Chart1_Step17_sub27 : List BankStep := [
  .comb 7165 [(6812,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 1)])],
  .comb 7166 [(6813,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 3 1)])],
  .comb 7167 [(7059,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 1)])],
  .comb 7168 [(6815,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub27 = true := by decide +kernel

def _p_Chart1_Step17_sub28 : List BankStep := [
  .divGuard 7169 7168 1,
  .comb 7170 [(6816,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m1 3 1)])],
  .comb 7171 [(6817,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 1)])],
  .comb 7172 [(6818,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub28 = true := by decide +kernel

def _p_Chart1_Step17_sub29 : List BankStep := [
  .comb 7173 [(6819,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1)])],
  .comb 7174 [(7020,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3)])],
  .comb 7175 [(7018,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2)])],
  .comb 7176 [(6822,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub29 = true := by decide +kernel

def _p_Chart1_Step17_sub30 : List BankStep := [
  .comb 7177 [(6823,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 3 2)])],
  .comb 7178 [(7019,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 2)])],
  .comb 7179 [(7063,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 1 3 1)])],
  .comb 7180 [(7064,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub30 = true := by decide +kernel

def _p_Chart1_Step17_sub31 : List BankStep := [
  .comb 7181 [(6828,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3)])],
  .comb 7182 [(7096,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7183 [(7111,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 2 3 2)])],
  .comb 7184 [(6831,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub31 = true := by decide +kernel

def _p_Chart1_Step17_sub32 : List BankStep := [
  .comb 7185 [(7067,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 4)])],
  .comb 7186 [(6834,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 2)])],
  .comb 7187 [(7023,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7188 [(7097,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub32 = true := by decide +kernel

def _p_Chart1_Step17_sub33 : List BankStep := [
  .comb 7189 [(6838,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 3 3 1)])],
  .comb 7190 [(6839,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 2 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 1)])],
  .comb 7191 [(7115,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 3 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2)])],
  .comb 7192 [(7092,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub33 = true := by decide +kernel

def _p_Chart1_Step17_sub34 : List BankStep := [
  .comb 7193 [(6842,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 2)])],
  .comb 7194 [(6846,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 1)])],
  .comb 7195 [(7042,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7196 [(6848,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub34 = true := by decide +kernel

def _p_Chart1_Step17_sub35 : List BankStep := [
  .divGuard 7197 7196 0,
  .comb 7198 [(7117,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 3)])],
  .comb 7199 [(7081,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 2 1 3 2)])],
  .divGuard 7200 7199 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub35 = true := by decide +kernel

def _p_Chart1_Step17_sub36 : List BankStep := [
  .comb 7201 [(7118,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 4)])],
  .comb 7202 [(6856,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 3 3 2)])],
  .comb 7203 [(6857,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 1)])],
  .comb 7204 [(6858,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub36 = true := by decide +kernel

def _p_Chart1_Step17_sub37 : List BankStep := [
  .comb 7205 [(6800,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 3)])],
  .comb 7206 [(7089,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 3)])],
  .comb 7207 [(7119,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 2)])],
  .comb 7208 [(7094,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub37 = true := by decide +kernel

def _p_Chart1_Step17_sub38 : List BankStep := [
  .comb 7209 [(7120,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(2689,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 3 3 5),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 5),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 2 3 3)])],
  .comb 7210 [(7203,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7197,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 1)])],
  .comb 7211 [(7150,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7197,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)])],
  .divGuard 7212 7211 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub38 = true := by decide +kernel

def _p_Chart1_Step17_sub39 : List BankStep := [
  .divGuard 7213 7212 4,
  .divGuard 7214 7213 5,
  .comb 7215 [(7087,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7197,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)])],
  .comb 7216 [(7207,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7197,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub39 = true := by decide +kernel

def _p_Chart1_Step17_sub40 : List BankStep := [
  .comb 7217 [(7183,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7197,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 2 1)])],
  .comb 7218 [(7188,[_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7197,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 2 1)])],
  .comb 7219 [(7072,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)])],
  .comb 7220 [(7125,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub40 = true := by decide +kernel

def _p_Chart1_Step17_sub41 : List BankStep := [
  .comb 7221 [(7086,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7222 [(7127,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7223 [(7215,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7224 [(5503,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub41 = true := by decide +kernel

def _p_Chart1_Step17_sub42 : List BankStep := [
  .divGuard 7225 7224 2,
  .comb 7226 [(7182,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 2 3 1)])],
  .comb 7227 [(7217,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 2 2)])],
  .comb 7228 [(5483,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub42 = true := by decide +kernel

def _p_Chart1_Step17_sub43 : List BankStep := [
  .comb 7229 [(7084,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 4 2 1 3 3)])],
  .comb 7230 [(7085,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 5 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 2 3 2)])],
  .comb 7231 [(7113,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 4 1 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 1)])],
  .comb 7232 [(7218,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub43 = true := by decide +kernel

def _p_Chart1_Step17_sub44 : List BankStep := [
  .comb 7233 [(4300,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 1)])],
  .comb 7234 [(7192,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 5 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 2 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 3 3 2)])],
  .comb 7235 [(7194,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 2 1)])],
  .comb 7236 [(6359,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub44 = true := by decide +kernel

def _p_Chart1_Step17_sub45 : List BankStep := [
  .comb 7237 [(7082,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 2 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 1 2 4 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 1 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 3 2 5 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 3 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 2 1)])],
  .comb 7238 [(7201,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 1 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7239 [(7210,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])],
  .comb 7240 [(7088,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub45 = true := by decide +kernel

def _p_Chart1_Step17_sub46 : List BankStep := [
  .comb 7241 [(7206,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 2)])],
  .comb 7242 [(7216,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 2)])],
  .comb 7243 [(7208,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 2 2)])],
  .comb 7244 [(7209,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7214,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub46 = true := by decide +kernel

def _p_Chart1_Step17_sub47 : List BankStep := [
  .comb 7245 [(7220,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 1)])],
  .comb 7246 [(7222,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])],
  .comb 7247 [(7106,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 2 3)])],
  .comb 7248 [(7029,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub47 = true := by decide +kernel

def _p_Chart1_Step17_sub48 : List BankStep := [
  .comb 7249 [(7030,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 2 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7250 [(7227,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 1)])],
  .comb 7251 [(7107,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7252 [(4947,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub48 = true := by decide +kernel

def _p_Chart1_Step17_sub49 : List BankStep := [
  .comb 7253 [(7226,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 2)])],
  .comb 7254 [(7184,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 3 1)])],
  .comb 7255 [(7228,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 1)])],
  .comb 7256 [(7230,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub49 = true := by decide +kernel

def _p_Chart1_Step17_sub50 : List BankStep := [
  .comb 7257 [(7231,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 5 3 1)])],
  .comb 7258 [(7232,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 1 2)])],
  .comb 7259 [(7191,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 1)])],
  .comb 7260 [(7198,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub50 = true := by decide +kernel

def _p_Chart1_Step17_sub51 : List BankStep := [
  .comb 7261 [(7238,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 1)])],
  .comb 7262 [(7241,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1)])],
  .comb 7263 [(7242,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 1 2)])],
  .comb 7264 [(7243,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7109,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub51 = true := by decide +kernel

def _p_Chart1_Step17_sub52 : List BankStep := [
  .comb 7265 [(7244,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7109,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 4 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 4 3 3)])],
  .comb 7266 [(7245,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2)])],
  .comb 7267 [(7221,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 1)])],
  .divGuard 7268 7267 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub52 = true := by decide +kernel

def _p_Chart1_Step17_sub53 : List BankStep := [
  .comb 7269 [(7223,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 1)])],
  .comb 7270 [(7248,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 2)])],
  .comb 7271 [(7249,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7272 [(7250,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub53 = true := by decide +kernel

def _p_Chart1_Step17_sub54 : List BankStep := [
  .comb 7273 [(7251,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 2)])],
  .comb 7274 [(7252,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 1 3 2)])],
  .comb 7275 [(7253,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 2 1 3 3)])],
  .comb 7276 [(7112,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub54 = true := by decide +kernel

def _p_Chart1_Step17_sub55 : List BankStep := [
  .comb 7277 [(7254,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 1 3 2)])],
  .comb 7278 [(7255,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2)])],
  .comb 7279 [(7256,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])],
  .comb 7280 [(7034,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub55 = true := by decide +kernel

def _p_Chart1_Step17_sub56 : List BankStep := [
  .comb 7281 [(7257,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 2)])],
  .comb 7282 [(7258,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1)])],
  .comb 7283 [(7114,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 2),_p_Chart1_Step17_tN 0 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 2 2 3 1)])],
  .comb 7284 [(7260,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub56 = true := by decide +kernel

def _p_Chart1_Step17_sub57 : List BankStep := [
  .comb 7285 [(7261,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2)])],
  .comb 7286 [(7262,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 2)])],
  .comb 7287 [(7263,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1)])],
  .comb 7288 [(7264,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub57 = true := by decide +kernel

def _p_Chart1_Step17_sub58 : List BankStep := [
  .comb 7289 [(7265,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7247,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1)])],
  .comb 7290 [(7266,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 6 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 4 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7291 [(7288,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 2 3 1)])],
  .comb 7292 [(7274,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 0 1)]),(7219,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub58 = true := by decide +kernel

def _p_Chart1_Step17_sub59 : List BankStep := [
  .comb 7293 [(7271,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 0 1)]),(7219,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 4 2 2 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 1 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 2 2 2 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 1 3 2)])],
  .comb 7294 [(7272,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 6 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 3 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 4 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 3 3 2)])],
  .comb 7295 [(7278,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7296 [(7229,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 2 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 3 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 1 3 5)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub59 = true := by decide +kernel

def _p_Chart1_Step17_sub60 : List BankStep := [
  .comb 7297 [(7279,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 3 3 2),_p_Chart1_Step17_tN 2 (_p_Chart1_Step17_m3 1 4 2 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 2 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 2 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 1 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 5 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 2 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 1),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m3 1 2 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 2 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 2 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 1 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 1 2 5 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 2 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 2 3 1)])],
  .comb 7298 [(7280,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 3)])],
  .comb 7299 [(7281,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 7 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 6 2 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 8 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 7 2 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 6 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 1)])],
  .comb 7300 [(7282,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 5 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 2 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub60 = true := by decide +kernel

def _p_Chart1_Step17_sub61 : List BankStep := [
  .comb 7301 [(7234,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 3 3 2),_p_Chart1_Step17_tN 2 (_p_Chart1_Step17_m3 1 2 2 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 2 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 2 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 1 2 5 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 2 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 3 3 4)])],
  .comb 7302 [(7284,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 2)])],
  .comb 7303 [(7237,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 1 2 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 2 2 5 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 2 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 2 4 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 4 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 2 2 3 3 4),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m3 0 2 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 2 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 2 1 3 4)])],
  .comb 7304 [(7285,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 6 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 2 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub61 = true := by decide +kernel

def _p_Chart1_Step17_sub62 : List BankStep := [
  .comb 7305 [(7276,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 0 1)]),(7219,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 2)])],
  .comb 7306 [(7277,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7307 [(7240,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 2 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 1 2 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 3 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7308 [(7286,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 3 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 5 2 1 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 4 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 2 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 3 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 3 2 1 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 2 2 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 2 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 2 2 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub62 = true := by decide +kernel

def _p_Chart1_Step17_sub63 : List BankStep := [
  .comb 7309 [(7287,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 5 2 1 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 1 3 1)])],
  .comb 7310 [(7289,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7219,[_p_Chart1_Step17_tP 4 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step17_tN 3 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step17_tN 3 (_p_Chart1_Step17_m3 1 7 2 1 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 6 2 2 3 4),_p_Chart1_Step17_tP 4 (_p_Chart1_Step17_m3 1 5 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 2 3 4)])],
  .comb 7311 [(7052,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 0 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)])],
  .comb 7312 [(7290,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 4 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 5 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 6 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub63 = true := by decide +kernel

def _p_Chart1_Step17_sub64 : List BankStep := [
  .comb 7313 [(7126,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2)])],
  .comb 7314 [(7246,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 6 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 3)])],
  .comb 7315 [(7128,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7316 [(7129,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub64 = true := by decide +kernel

def _p_Chart1_Step17_sub65 : List BankStep := [
  .comb 7317 [(7269,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 1)])],
  .comb 7318 [(7130,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7319 [(7131,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 3 1)])],
  .comb 7320 [(4531,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub65 = true := by decide +kernel

def _p_Chart1_Step17_sub66 : List BankStep := [
  .comb 7321 [(7132,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 3 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 2)])],
  .comb 7322 [(4539,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 2)])],
  .comb 7323 [(4563,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 1 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 0 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 1 1)])],
  .comb 7324 [(7133,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub66 = true := by decide +kernel

def _p_Chart1_Step17_sub67 : List BankStep := [
  .comb 7325 [(6783,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 1)])],
  .comb 7326 [(4249,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 2 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 2 2)])],
  .comb 7327 [(6784,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7328 [(7134,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub67 = true := by decide +kernel

def _p_Chart1_Step17_sub68 : List BankStep := [
  .comb 7329 [(7065,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 3 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7330 [(7135,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 3)])],
  .comb 7331 [(7136,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 2)])],
  .comb 7332 [(7137,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub68 = true := by decide +kernel

def _p_Chart1_Step17_sub69 : List BankStep := [
  .comb 7333 [(7139,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 2)])],
  .comb 7334 [(7141,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 2)])],
  .comb 7335 [(7143,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 4)])],
  .comb 7336 [(7145,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub69 = true := by decide +kernel

def _p_Chart1_Step17_sub70 : List BankStep := [
  .comb 7337 [(7146,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 2 1 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7338 [(7147,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7339 [(7148,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 1 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 4 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 6 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 5 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 1 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 1 3 2)])],
  .comb 7340 [(7205,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub70 = true := by decide +kernel

def _p_Chart1_Step17_sub71 : List BankStep := [
  .comb 7341 [(7155,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 2)])],
  .comb 7342 [(7156,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 6 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 5 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 5 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7343 [(7157,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7344 [(7158,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub71 = true := by decide +kernel

def _p_Chart1_Step17_sub72 : List BankStep := [
  .comb 7345 [(7159,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 3)])],
  .comb 7346 [(7160,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 3)])],
  .comb 7347 [(7161,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 3 2)])],
  .comb 7348 [(7162,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub72 = true := by decide +kernel

def _p_Chart1_Step17_sub73 : List BankStep := [
  .comb 7349 [(7163,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2)])],
  .comb 7350 [(7164,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 3 1 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])],
  .comb 7351 [(7165,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 2)])],
  .comb 7352 [(7166,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub73 = true := by decide +kernel

def _p_Chart1_Step17_sub74 : List BankStep := [
  .comb 7353 [(7167,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7354 [(7062,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m2 0 1 1 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 0 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 1 3)])],
  .divGuard 7355 7354 4,
  .divGuard 7356 7355 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub74 = true := by decide +kernel

def _p_Chart1_Step17_sub75 : List BankStep := [
  .comb 7357 [(7170,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 2 3 2)])],
  .comb 7358 [(7169,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 2)])],
  .comb 7359 [(7171,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 3 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 2)])],
  .comb 7360 [(7173,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 1 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub75 = true := by decide +kernel

def _p_Chart1_Step17_sub76 : List BankStep := [
  .comb 7361 [(7174,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 2)])],
  .comb 7362 [(7175,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 1)])],
  .comb 7363 [(7176,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 2)])],
  .comb 7364 [(7177,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub76 = true := by decide +kernel

def _p_Chart1_Step17_sub77 : List BankStep := [
  .comb 7365 [(7172,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 1)])],
  .comb 7366 [(7178,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 3)])],
  .comb 7367 [(7179,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 3 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 1)])],
  .comb 7368 [(6826,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub77 = true := by decide +kernel

def _p_Chart1_Step17_sub78 : List BankStep := [
  .comb 7369 [(7180,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 1)])],
  .comb 7370 [(7181,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 2)])],
  .comb 7371 [(7275,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 5 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 4)])],
  .comb 7372 [(7294,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 4 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 6 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 6 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 5 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 7 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 8 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 7 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 6 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 6 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 5 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub78 = true := by decide +kernel

def _p_Chart1_Step17_sub79 : List BankStep := [
  .comb 7373 [(7306,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 5 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 6 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 5 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7374 [(7185,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 2 2 3 1)])],
  .comb 7375 [(7298,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 6 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 5 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 2)])],
  .comb 7376 [(7186,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 5 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub79 = true := by decide +kernel

def _p_Chart1_Step17_sub80 : List BankStep := [
  .comb 7377 [(6835,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 1 2 1 3 2)])],
  .comb 7378 [(7187,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 1 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 3 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 3 2)])],
  .comb 7379 [(7300,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 3 1 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 5 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 5 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 6 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 6 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 1)])],
  .comb 7380 [(7189,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 3 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 5 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub80 = true := by decide +kernel

def _p_Chart1_Step17_sub81 : List BankStep := [
  .comb 7381 [(7233,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 1)])],
  .divGuard 7382 7381 2,
  .comb 7383 [(7283,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 4 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 2 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 5 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])],
  .comb 7384 [(7190,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub81 = true := by decide +kernel

def _p_Chart1_Step17_sub82 : List BankStep := [
  .comb 7385 [(7259,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 3 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 4 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 5 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 6 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 1 2 1 3 1)])],
  .comb 7386 [(7301,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 1)])],
  .comb 7387 [(7193,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 3 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 1 1 4 3 3),_p_Chart1_Step17_tP 4 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 0 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 5 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 1 3 1)])],
  .comb 7388 [(7195,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub82 = true := by decide +kernel

def _p_Chart1_Step17_sub83 : List BankStep := [
  .comb 7389 [(7235,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 2)])],
  .comb 7390 [(7302,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 7 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 1 3 4)])],
  .comb 7391 [(7202,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 4 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 3 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 1 2 1 3 3)])],
  .comb 7392 [(7304,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 5 2 1 3 4),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 4 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 2 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 5 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 5)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub83 = true := by decide +kernel

def _p_Chart1_Step17_sub84 : List BankStep := [
  .comb 7393 [(7204,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m1 2 1)]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 3 3 4)])],
  .comb 7394 [(7116,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 3 1)])],
  .comb 7395 [(7307,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 2 2 1 3 2)])],
  .comb 7396 [(7308,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 7 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 6 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 2 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub84 = true := by decide +kernel

def _p_Chart1_Step17_sub85 : List BankStep := [
  .comb 7397 [(7309,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 5 2 1 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 6 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 7 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 6 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 5 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 1 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 4 3 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 1)])],
  .comb 7398 [(7291,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 5 2 1 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 2 1 6 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 0 2 1 4 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 2 1 2 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 0 2 1 2 3 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 7 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 3 3)])],
  .comb 7399 [(7310,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7061,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 5 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 4 2 4 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 4 2 1 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 3 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 4 1 2 2 4 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 4 1 2 2 1 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 6 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 6 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 5 2 4 3 2),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 3 1 5 2 1 3 5),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 3 1 5 3 6),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 4 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 4 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 4 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 5),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 3 1 3 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 3 1 3 3 6),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 7 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 6 2 1 3 5),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m3 0 2 1 6 3 6),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 5),_p_Chart1_Step17_tN 2 (_p_Chart1_Step17_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step17_tN 2 (_p_Chart1_Step17_m3 0 2 1 4 3 6),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 4 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m4 0 2 1 2 2 2 3 4),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 8 2 2 3 3),_p_Chart1_Step17_tN 2 (_p_Chart1_Step17_m3 0 1 1 7 3 6),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 5 2 3 3 1),_p_Chart1_Step17_tN 3 (_p_Chart1_Step17_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step17_tP 3 (_p_Chart1_Step17_m3 0 1 1 5 3 6),_p_Chart1_Step17_tN 5 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step17_tP 4 (_p_Chart1_Step17_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step17_tN 2 (_p_Chart1_Step17_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 8 3 6),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 7 2 2 3 3),_p_Chart1_Step17_tP 2 (_p_Chart1_Step17_m3 1 6 2 2 3 4),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 6 2 1 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 6 3 6),_p_Chart1_Step17_tP 4 (_p_Chart1_Step17_m3 1 5 2 2 3 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 1 3 4),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 4 2 2 3 4),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 4 2 1 3 3),_p_Chart1_Step17_tN 1 (_p_Chart1_Step17_m3 1 3 2 2 3 3),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 1 3 4)])],
  .comb 7400 [(7398,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7382,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 3 2 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 2 3),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 0 1 1 1 2 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub85 = true := by decide +kernel

def _p_Chart1_Step17_sub86 : List BankStep := [
  .comb 7401 [(7399,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7382,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 5 2 2 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 4 2 3 3 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 1 3 2 2 3 2),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m3 1 2 2 3 3 2)])],
  .comb 7402 [(7268,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7382,[_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 3 2 1),_p_Chart1_Step17_tP 1 (_p_Chart1_Step17_m2 1 2 2 2),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 2 1),_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m1 2 2)])],
  .comb 7403 [(7394,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7382,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m2 1 1 2 2)])],
  .comb 7404 [(7389,[_p_Chart1_Step17_tP 1 _p_Chart1_Step17_m0]),(7382,[_p_Chart1_Step17_tN 0 (_p_Chart1_Step17_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step17_sub86 = true := by decide +kernel

def stepChunk17 : List BankStep := _p_Chart1_Step17_sub0 ++ _p_Chart1_Step17_sub1 ++ _p_Chart1_Step17_sub2 ++ _p_Chart1_Step17_sub3 ++ _p_Chart1_Step17_sub4 ++ _p_Chart1_Step17_sub5 ++ _p_Chart1_Step17_sub6 ++ _p_Chart1_Step17_sub7 ++ _p_Chart1_Step17_sub8 ++ _p_Chart1_Step17_sub9 ++ _p_Chart1_Step17_sub10 ++ _p_Chart1_Step17_sub11 ++ _p_Chart1_Step17_sub12 ++ _p_Chart1_Step17_sub13 ++ _p_Chart1_Step17_sub14 ++ _p_Chart1_Step17_sub15 ++ _p_Chart1_Step17_sub16 ++ _p_Chart1_Step17_sub17 ++ _p_Chart1_Step17_sub18 ++ _p_Chart1_Step17_sub19 ++ _p_Chart1_Step17_sub20 ++ _p_Chart1_Step17_sub21 ++ _p_Chart1_Step17_sub22 ++ _p_Chart1_Step17_sub23 ++ _p_Chart1_Step17_sub24 ++ _p_Chart1_Step17_sub25 ++ _p_Chart1_Step17_sub26 ++ _p_Chart1_Step17_sub27 ++ _p_Chart1_Step17_sub28 ++ _p_Chart1_Step17_sub29 ++ _p_Chart1_Step17_sub30 ++ _p_Chart1_Step17_sub31 ++ _p_Chart1_Step17_sub32 ++ _p_Chart1_Step17_sub33 ++ _p_Chart1_Step17_sub34 ++ _p_Chart1_Step17_sub35 ++ _p_Chart1_Step17_sub36 ++ _p_Chart1_Step17_sub37 ++ _p_Chart1_Step17_sub38 ++ _p_Chart1_Step17_sub39 ++ _p_Chart1_Step17_sub40 ++ _p_Chart1_Step17_sub41 ++ _p_Chart1_Step17_sub42 ++ _p_Chart1_Step17_sub43 ++ _p_Chart1_Step17_sub44 ++ _p_Chart1_Step17_sub45 ++ _p_Chart1_Step17_sub46 ++ _p_Chart1_Step17_sub47 ++ _p_Chart1_Step17_sub48 ++ _p_Chart1_Step17_sub49 ++ _p_Chart1_Step17_sub50 ++ _p_Chart1_Step17_sub51 ++ _p_Chart1_Step17_sub52 ++ _p_Chart1_Step17_sub53 ++ _p_Chart1_Step17_sub54 ++ _p_Chart1_Step17_sub55 ++ _p_Chart1_Step17_sub56 ++ _p_Chart1_Step17_sub57 ++ _p_Chart1_Step17_sub58 ++ _p_Chart1_Step17_sub59 ++ _p_Chart1_Step17_sub60 ++ _p_Chart1_Step17_sub61 ++ _p_Chart1_Step17_sub62 ++ _p_Chart1_Step17_sub63 ++ _p_Chart1_Step17_sub64 ++ _p_Chart1_Step17_sub65 ++ _p_Chart1_Step17_sub66 ++ _p_Chart1_Step17_sub67 ++ _p_Chart1_Step17_sub68 ++ _p_Chart1_Step17_sub69 ++ _p_Chart1_Step17_sub70 ++ _p_Chart1_Step17_sub71 ++ _p_Chart1_Step17_sub72 ++ _p_Chart1_Step17_sub73 ++ _p_Chart1_Step17_sub74 ++ _p_Chart1_Step17_sub75 ++ _p_Chart1_Step17_sub76 ++ _p_Chart1_Step17_sub77 ++ _p_Chart1_Step17_sub78 ++ _p_Chart1_Step17_sub79 ++ _p_Chart1_Step17_sub80 ++ _p_Chart1_Step17_sub81 ++ _p_Chart1_Step17_sub82 ++ _p_Chart1_Step17_sub83 ++ _p_Chart1_Step17_sub84 ++ _p_Chart1_Step17_sub85 ++ _p_Chart1_Step17_sub86

theorem step17_ok : checkStepChunk bank (deg3Guards 1) stepChunk17 = true := by
  unfold stepChunk17 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
