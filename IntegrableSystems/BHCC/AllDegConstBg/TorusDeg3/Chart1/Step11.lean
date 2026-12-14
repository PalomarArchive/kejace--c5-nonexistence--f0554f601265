module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step11_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step11_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step11_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step11_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step11_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step11_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step11_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step11_sub0 : List BankStep := [
  .comb 5043 [(2788,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5044 [(4116,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5045 [(4912,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 1 2)])],
  .comb 5046 [(4118,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub0 = true := by decide +kernel

def _p_Chart1_Step11_sub1 : List BankStep := [
  .comb 5047 [(4875,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5048 [(4876,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5049 [(4102,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 2)])],
  .comb 5050 [(4951,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub1 = true := by decide +kernel

def _p_Chart1_Step11_sub2 : List BankStep := [
  .comb 5051 [(4119,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 2 2 1 3 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 2 3 1)])],
  .comb 5052 [(4877,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 2)])],
  .comb 5053 [(4915,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 1 3 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 3 1)])],
  .comb 5054 [(4916,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub2 = true := by decide +kernel

def _p_Chart1_Step11_sub3 : List BankStep := [
  .comb 5055 [(4792,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5056 [(4953,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 2)])],
  .comb 5057 [(4112,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 3 3 2)])],
  .comb 5058 [(4121,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub3 = true := by decide +kernel

def _p_Chart1_Step11_sub4 : List BankStep := [
  .divGuard 5059 5058 2,
  .divGuard 5060 5059 3,
  .comb 5061 [(4917,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 2 2 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 2 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 1 2 2 3 1)])],
  .comb 5062 [(4879,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub4 = true := by decide +kernel

def _p_Chart1_Step11_sub5 : List BankStep := [
  .comb 5063 [(5012,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 2 3 2)])],
  .comb 5064 [(4646,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5065 [(4814,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5066 [(4922,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub5 = true := by decide +kernel

def _p_Chart1_Step11_sub6 : List BankStep := [
  .comb 5067 [(4924,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 2 2 1 3 1)])],
  .comb 5068 [(4126,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0])],
  .divGuard 5069 5068 2,
  .divGuard 5070 5069 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub6 = true := by decide +kernel

def _p_Chart1_Step11_sub7 : List BankStep := [
  .comb 5071 [(4957,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 2 2 2 3 1)])],
  .comb 5072 [(4926,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 3 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 2 2 2 3 1)])],
  .comb 5073 [(4884,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 _p_Chart1_Step11_m0])],
  .divGuard 5074 5073 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub7 = true := by decide +kernel

def _p_Chart1_Step11_sub8 : List BankStep := [
  .divGuard 5075 5074 3,
  .comb 5076 [(4130,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 2 2 1)])],
  .comb 5077 [(4930,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 1)])],
  .comb 5078 [(4132,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub8 = true := by decide +kernel

def _p_Chart1_Step11_sub9 : List BankStep := [
  .comb 5079 [(4889,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 2 2 1)])],
  .comb 5080 [(4931,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 1 1 2 2 2)])],
  .comb 5081 [(4891,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 1 1 3 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 2)])],
  .comb 5082 [(2844,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub9 = true := by decide +kernel

def _p_Chart1_Step11_sub10 : List BankStep := [
  .comb 5083 [(4134,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])],
  .comb 5084 [(4892,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 2 2 1)])],
  .comb 5085 [(4933,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5086 [(2859,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub10 = true := by decide +kernel

def _p_Chart1_Step11_sub11 : List BankStep := [
  .comb 5087 [(4113,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 2 3 1)])],
  .comb 5088 [(4894,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1)])],
  .comb 5089 [(4935,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1)])],
  .comb 5090 [(4936,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub11 = true := by decide +kernel

def _p_Chart1_Step11_sub12 : List BankStep := [
  .comb 5091 [(4897,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 2 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 2)])],
  .comb 5092 [(4937,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 2 2 1)])],
  .comb 5093 [(4898,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5094 [(5031,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub12 = true := by decide +kernel

def _p_Chart1_Step11_sub13 : List BankStep := [
  .comb 5095 [(4861,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5096 [(4671,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5097 [(5032,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 2)])],
  .comb 5098 [(5037,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub13 = true := by decide +kernel

def _p_Chart1_Step11_sub14 : List BankStep := [
  .comb 5099 [(4904,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m2 0 1 1 3),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5100 [(4149,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 1 1 2 3 1)])],
  .comb 5101 [(4153,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4886,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5102 [(4651,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub14 = true := by decide +kernel

def _p_Chart1_Step11_sub15 : List BankStep := [
  .comb 5103 [(4430,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5104 [(3558,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5105 [(3562,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5106 [(3563,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub15 = true := by decide +kernel

def _p_Chart1_Step11_sub16 : List BankStep := [
  .comb 5107 [(5052,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5108 [(4483,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5109 [(3565,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 1 2 2 3 1)])],
  .comb 5110 [(2642,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub16 = true := by decide +kernel

def _p_Chart1_Step11_sub17 : List BankStep := [
  .comb 5111 [(3569,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5075,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 1 3 1)])],
  .comb 5112 [(3616,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 3 1)])],
  .divGuard 5113 5112 1,
  .comb 5114 [(4552,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub17 = true := by decide +kernel

def _p_Chart1_Step11_sub18 : List BankStep := [
  .comb 5115 [(3413,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5116 [(3414,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .divGuard 5117 5116 1,
  .comb 5118 [(5070,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tN 0 _p_Chart1_Step11_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub18 = true := by decide +kernel

def _p_Chart1_Step11_sub19 : List BankStep := [
  .comb 5119 [(5049,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 2)])],
  .comb 5120 [(5051,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 2)])],
  .comb 5121 [(2917,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 1)])],
  .comb 5122 [(4573,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub19 = true := by decide +kernel

def _p_Chart1_Step11_sub20 : List BankStep := [
  .comb 5123 [(3404,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5124 [(5100,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 2)])],
  .comb 5125 [(5057,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 2)])],
  .comb 5126 [(3056,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub20 = true := by decide +kernel

def _p_Chart1_Step11_sub21 : List BankStep := [
  .comb 5127 [(5087,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5060,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5128 [(4910,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5129 [(2936,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])],
  .comb 5130 [(2986,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub21 = true := by decide +kernel

def _p_Chart1_Step11_sub22 : List BankStep := [
  .comb 5131 [(4911,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 3 1)])],
  .comb 5132 [(5048,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5133 [(5001,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5134 [(5119,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub22 = true := by decide +kernel

def _p_Chart1_Step11_sub23 : List BankStep := [
  .comb 5135 [(5120,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 2 2 1 3 2)])],
  .comb 5136 [(5050,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 2 3 2)])],
  .comb 5137 [(5053,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 1 3 2)])],
  .comb 5138 [(5055,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub23 = true := by decide +kernel

def _p_Chart1_Step11_sub24 : List BankStep := [
  .comb 5139 [(4374,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5140 [(4794,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 1)])],
  .comb 5141 [(5056,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 2 3 2)])],
  .comb 5142 [(5109,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub24 = true := by decide +kernel

def _p_Chart1_Step11_sub25 : List BankStep := [
  .comb 5143 [(5061,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 1 1 2 2 3 1)])],
  .comb 5144 [(5062,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5145 [(4918,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5146 [(4767,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub25 = true := by decide +kernel

def _p_Chart1_Step11_sub26 : List BankStep := [
  .comb 5147 [(4919,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])],
  .comb 5148 [(4920,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5149 [(5063,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 3 3 1)])],
  .comb 5150 [(5064,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub26 = true := by decide +kernel

def _p_Chart1_Step11_sub27 : List BankStep := [
  .comb 5151 [(4840,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5152 [(4921,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])],
  .comb 5153 [(5066,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5154 [(4923,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub27 = true := by decide +kernel

def _p_Chart1_Step11_sub28 : List BankStep := [
  .comb 5155 [(5102,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5156 [(5114,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 2)])],
  .comb 5157 [(4950,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 2)])],
  .comb 5158 [(4952,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub28 = true := by decide +kernel

def _p_Chart1_Step11_sub29 : List BankStep := [
  .comb 5159 [(5067,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 2 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5160 [(4960,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])],
  .comb 5161 [(5015,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 2 3 2)])],
  .comb 5162 [(5072,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub29 = true := by decide +kernel

def _p_Chart1_Step11_sub30 : List BankStep := [
  .comb 5163 [(4959,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5164 [(4929,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 3 3 1)])],
  .comb 5165 [(4927,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 2 3 2)])],
  .comb 5166 [(4928,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub30 = true := by decide +kernel

def _p_Chart1_Step11_sub31 : List BankStep := [
  .comb 5167 [(5080,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 3)])],
  .comb 5168 [(5081,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 1 1 2 2 2)])],
  .comb 5169 [(4786,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])],
  .comb 5170 [(5082,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub31 = true := by decide +kernel

def _p_Chart1_Step11_sub32 : List BankStep := [
  .comb 5171 [(5121,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 2 3)])],
  .comb 5172 [(4789,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5173 [(5122,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 3 1 1 2 2)])],
  .comb 5174 [(4799,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub32 = true := by decide +kernel

def _p_Chart1_Step11_sub33 : List BankStep := [
  .comb 5175 [(5084,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 2)])],
  .comb 5176 [(5126,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])],
  .comb 5177 [(5127,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 2 2 1 3 1)])],
  .comb 5178 [(5111,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub33 = true := by decide +kernel

def _p_Chart1_Step11_sub34 : List BankStep := [
  .divGuard 5179 5178 3,
  .comb 5180 [(4934,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 2)])],
  .comb 5181 [(5088,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 3 3 1)])],
  .comb 5182 [(5089,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub34 = true := by decide +kernel

def _p_Chart1_Step11_sub35 : List BankStep := [
  .comb 5183 [(4985,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1)])],
  .comb 5184 [(5092,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 2)])],
  .comb 5185 [(4987,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5186 [(4941,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub35 = true := by decide +kernel

def _p_Chart1_Step11_sub36 : List BankStep := [
  .comb 5187 [(4781,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 1)])],
  .comb 5188 [(4954,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 3 3 2)])],
  .comb 5189 [(4943,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 2)])],
  .comb 5190 [(4944,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub36 = true := by decide +kernel

def _p_Chart1_Step11_sub37 : List BankStep := [
  .comb 5191 [(4791,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5192 [(5098,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 3)])],
  .comb 5193 [(5099,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5194 [(5124,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub37 = true := by decide +kernel

def _p_Chart1_Step11_sub38 : List BankStep := [
  .comb 5195 [(5038,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 1 3 2)])],
  .comb 5196 [(4798,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5197 [(4949,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 2)])],
  .comb 5198 [(5016,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub38 = true := by decide +kernel

def _p_Chart1_Step11_sub39 : List BankStep := [
  .comb 5199 [(5090,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5200 [(5123,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 3)])],
  .comb 5201 [(5077,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 2)])],
  .comb 5202 [(5091,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5106,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub39 = true := by decide +kernel

def _p_Chart1_Step11_sub40 : List BankStep := [
  .comb 5203 [(4812,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5204 [(4092,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5205 [(4973,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5206 [(5042,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub40 = true := by decide +kernel

def _p_Chart1_Step11_sub41 : List BankStep := [
  .comb 5207 [(4174,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 3 3 2)])],
  .comb 5208 [(3422,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 1 3 1)])],
  .comb 5209 [(4637,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 3 1)])],
  .comb 5210 [(4961,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub41 = true := by decide +kernel

def _p_Chart1_Step11_sub42 : List BankStep := [
  .comb 5211 [(3757,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5212 [(4175,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 2 3 2)])],
  .comb 5213 [(4638,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5214 [(4962,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub42 = true := by decide +kernel

def _p_Chart1_Step11_sub43 : List BankStep := [
  .comb 5215 [(4641,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 1)])],
  .comb 5216 [(5138,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5217 [(4640,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 1 2 2 3 2)])],
  .comb 5218 [(4642,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 2 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 2 3 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub43 = true := by decide +kernel

def _p_Chart1_Step11_sub44 : List BankStep := [
  .comb 5219 [(4187,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 3)])],
  .comb 5220 [(4831,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 2)])],
  .comb 5221 [(4438,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 1)])],
  .comb 5222 [(4644,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub44 = true := by decide +kernel

def _p_Chart1_Step11_sub45 : List BankStep := [
  .comb 5223 [(4965,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 2)])],
  .comb 5224 [(4966,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5225 [(4190,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 2)])],
  .comb 5226 [(3625,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub45 = true := by decide +kernel

def _p_Chart1_Step11_sub46 : List BankStep := [
  .comb 5227 [(5010,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5228 [(5146,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 2)])],
  .comb 5229 [(5148,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 2 3 1)])],
  .comb 5230 [(5149,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub46 = true := by decide +kernel

def _p_Chart1_Step11_sub47 : List BankStep := [
  .comb 5231 [(5150,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5232 [(4968,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])],
  .comb 5233 [(4648,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 1)])],
  .comb 5234 [(5151,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub47 = true := by decide +kernel

def _p_Chart1_Step11_sub48 : List BankStep := [
  .comb 5235 [(4969,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5236 [(4164,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5237 [(4650,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 2 2 3 1)])],
  .comb 5238 [(4971,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub48 = true := by decide +kernel

def _p_Chart1_Step11_sub49 : List BankStep := [
  .comb 5239 [(4972,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5240 [(5155,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5241 [(4652,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])],
  .comb 5242 [(4844,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub49 = true := by decide +kernel

def _p_Chart1_Step11_sub50 : List BankStep := [
  .comb 5243 [(4655,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0])],
  .divGuard 5244 5243 1,
  .comb 5245 [(4176,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 2 3 1)])],
  .comb 5246 [(4977,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub50 = true := by decide +kernel

def _p_Chart1_Step11_sub51 : List BankStep := [
  .comb 5247 [(4978,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])],
  .comb 5248 [(4178,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5249 [(4179,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 2 3 1)])],
  .comb 5250 [(2485,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub51 = true := by decide +kernel

def _p_Chart1_Step11_sub52 : List BankStep := [
  .comb 5251 [(4851,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 2)])],
  .comb 5252 [(4979,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 2)])],
  .comb 5253 [(3629,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5254 [(3630,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub52 = true := by decide +kernel

def _p_Chart1_Step11_sub53 : List BankStep := [
  .comb 5255 [(3631,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 2)])],
  .comb 5256 [(3632,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5257 [(4660,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 2)])],
  .comb 5258 [(4661,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub53 = true := by decide +kernel

def _p_Chart1_Step11_sub54 : List BankStep := [
  .comb 5259 [(4854,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .divGuard 5260 5259 1,
  .comb 5261 [(4980,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 3 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 2 3 1)])],
  .comb 5262 [(4981,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub54 = true := by decide +kernel

def _p_Chart1_Step11_sub55 : List BankStep := [
  .comb 5263 [(4191,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 2 2 2 3 2)])],
  .comb 5264 [(3493,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5265 [(3633,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5266 [(3634,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub55 = true := by decide +kernel

def _p_Chart1_Step11_sub56 : List BankStep := [
  .comb 5267 [(4158,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5268 [(4159,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 2)])],
  .comb 5269 [(4161,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5270 [(4982,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub56 = true := by decide +kernel

def _p_Chart1_Step11_sub57 : List BankStep := [
  .comb 5271 [(3635,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5272 [(3636,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 3 1)])],
  .comb 5273 [(4167,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5274 [(4856,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub57 = true := by decide +kernel

def _p_Chart1_Step11_sub58 : List BankStep := [
  .comb 5275 [(4983,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1)])],
  .comb 5276 [(4984,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 2)])],
  .comb 5277 [(5183,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1)])],
  .comb 5278 [(4668,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 2 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 1 3 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub58 = true := by decide +kernel

def _p_Chart1_Step11_sub59 : List BankStep := [
  .comb 5279 [(5030,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5280 [(5093,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5281 [(5096,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5282 [(5097,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub59 = true := by decide +kernel

def _p_Chart1_Step11_sub60 : List BankStep := [
  .comb 5283 [(4986,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5284 [(5185,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 3 1)])],
  .comb 5285 [(4988,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5286 [(3637,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub60 = true := by decide +kernel

def _p_Chart1_Step11_sub61 : List BankStep := [
  .comb 5287 [(3638,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5288 [(3639,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5289 [(5036,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])],
  .comb 5290 [(4992,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub61 = true := by decide +kernel

def _p_Chart1_Step11_sub62 : List BankStep := [
  .comb 5291 [(5193,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 2)])],
  .comb 5292 [(4993,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 1 3 1)])],
  .comb 5293 [(4156,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 2 2)])],
  .comb 5294 [(4680,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub62 = true := by decide +kernel

def _p_Chart1_Step11_sub63 : List BankStep := [
  .comb 5295 [(4165,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 2 2 3 1)])],
  .comb 5296 [(4681,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5297 [(4093,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5298 [(4169,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub63 = true := by decide +kernel

def _p_Chart1_Step11_sub64 : List BankStep := [
  .comb 5299 [(4170,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 2)])],
  .comb 5300 [(4172,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 2)])],
  .comb 5301 [(2717,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 3 1)])],
  .comb 5302 [(2718,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub64 = true := by decide +kernel

def _p_Chart1_Step11_sub65 : List BankStep := [
  .comb 5303 [(3339,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5304 [(3340,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5305 [(3640,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5306 [(4173,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub65 = true := by decide +kernel

def _p_Chart1_Step11_sub66 : List BankStep := [
  .comb 5307 [(3641,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5308 [(5000,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4975,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m2 0 1 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5309 [(5203,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 1 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 3),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5310 [(4817,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub66 = true := by decide +kernel

def _p_Chart1_Step11_sub67 : List BankStep := [
  .comb 5311 [(4296,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5312 [(3345,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])],
  .comb 5313 [(5115,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5314 [(5117,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub67 = true := by decide +kernel

def _p_Chart1_Step11_sub68 : List BankStep := [
  .comb 5315 [(5244,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5316 [(5245,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5317 [(3418,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5318 [(4605,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub68 = true := by decide +kernel

def _p_Chart1_Step11_sub69 : List BankStep := [
  .comb 5319 [(4828,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 1)])],
  .comb 5320 [(4837,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 2 2 2)])],
  .comb 5321 [(4838,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 3 1 2 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 1 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5322 [(4836,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 2 2 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub69 = true := by decide +kernel

def _p_Chart1_Step11_sub70 : List BankStep := [
  .comb 5323 [(5215,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 3 1)])],
  .comb 5324 [(4303,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5325 [(4437,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5326 [(5251,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 3 1 4 2 2),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 2 1 2 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub70 = true := by decide +kernel

def _p_Chart1_Step11_sub71 : List BankStep := [
  .comb 5327 [(5222,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 1 1)])],
  .comb 5328 [(5140,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 2 1)])],
  .comb 5329 [(5220,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5330 [(5224,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 1 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub71 = true := by decide +kernel

def _p_Chart1_Step11_sub72 : List BankStep := [
  .comb 5331 [(5173,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 4 1 1 2 1),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 3 1 2 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 3 1 1 2 2)])],
  .comb 5332 [(5225,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 2 3 2)])],
  .comb 5333 [(4835,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 3 2 1)])],
  .comb 5334 [(5227,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub72 = true := by decide +kernel

def _p_Chart1_Step11_sub73 : List BankStep := [
  .comb 5335 [(5229,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5336 [(5230,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 3 3 1)])],
  .comb 5337 [(5233,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5338 [(5232,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 2 1 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub73 = true := by decide +kernel

def _p_Chart1_Step11_sub74 : List BankStep := [
  .comb 5339 [(4842,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 3 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 2)])],
  .comb 5340 [(4819,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 1 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 1 2)])],
  .comb 5341 [(5156,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 2 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 2)])],
  .comb 5342 [(4825,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub74 = true := by decide +kernel

def _p_Chart1_Step11_sub75 : List BankStep := [
  .comb 5343 [(5242,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 3 1 3 2 1 3 1)])],
  .comb 5344 [(5205,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5345 [(4849,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5346 [(5247,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 4 1 3 2 1 3 1),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 3 1 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub75 = true := by decide +kernel

def _p_Chart1_Step11_sub76 : List BankStep := [
  .comb 5347 [(4976,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 3 1 3 2 1 3 2)])],
  .comb 5348 [(5246,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 3 1 4 2 1 3 1),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 2 1 2 3 1)])],
  .comb 5349 [(5252,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 4 1 3 2 2),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 3 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 3)])],
  .comb 5350 [(5250,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub76 = true := by decide +kernel

def _p_Chart1_Step11_sub77 : List BankStep := [
  .comb 5351 [(4829,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 0 2)])],
  .comb 5352 [(5253,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 0 2)])],
  .comb 5353 [(5254,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 2)])],
  .comb 5354 [(4832,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub77 = true := by decide +kernel

def _p_Chart1_Step11_sub78 : List BankStep := [
  .comb 5355 [(4833,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])],
  .comb 5356 [(5260,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 1)])],
  .comb 5357 [(5261,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m3 0 2 2 1 3 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 2)])],
  .comb 5358 [(5262,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub78 = true := by decide +kernel

def _p_Chart1_Step11_sub79 : List BankStep := [
  .comb 5359 [(5263,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 2)])],
  .comb 5360 [(4811,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 2 2 2)])],
  .comb 5361 [(5234,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 3 1 3 2 2),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5362 [(5065,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 2 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub79 = true := by decide +kernel

def _p_Chart1_Step11_sub80 : List BankStep := [
  .comb 5363 [(5235,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 1 2 3)])],
  .comb 5364 [(4815,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5365 [(4816,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5366 [(5268,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub80 = true := by decide +kernel

def _p_Chart1_Step11_sub81 : List BankStep := [
  .comb 5367 [(5271,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 3 2)])],
  .comb 5368 [(5272,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 2)])],
  .comb 5369 [(5275,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 4 1 3 2 2 3 1),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 3 3 1)])],
  .comb 5370 [(5274,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 3 1 3 2 3 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub81 = true := by decide +kernel

def _p_Chart1_Step11_sub82 : List BankStep := [
  .comb 5371 [(5270,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 3 1 4 2 2 3 1),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1)])],
  .comb 5372 [(5276,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 2 3 2)])],
  .comb 5373 [(5277,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 3 1 3 2 3 3 1),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 3 3 1)])],
  .comb 5374 [(4860,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub82 = true := by decide +kernel

def _p_Chart1_Step11_sub83 : List BankStep := [
  .comb 5375 [(5095,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 3 1 2 2 2),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5376 [(5284,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 2 1 3 1)])],
  .comb 5377 [(4822,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0])],
  .comb 5378 [(5285,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub83 = true := by decide +kernel

def _p_Chart1_Step11_sub84 : List BankStep := [
  .comb 5379 [(4827,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5380 [(4989,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 2 2 2 3 2)])],
  .comb 5381 [(4990,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 4 1 3 2 2 3 2),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 2 3 2)])],
  .comb 5382 [(4991,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 4 1 3 2 3 3 1),_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub84 = true := by decide +kernel

def _p_Chart1_Step11_sub85 : List BankStep := [
  .comb 5383 [(5290,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 0 4 1 2 2 2),_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m2 0 3 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 2 3)])],
  .comb 5384 [(5292,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 2 1 3 2)])],
  .comb 5385 [(3614,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5386 [(4995,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub85 = true := by decide +kernel

def _p_Chart1_Step11_sub86 : List BankStep := [
  .comb 5387 [(5239,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 3)])],
  .comb 5388 [(4820,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5389 [(4821,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])],
  .comb 5390 [(5299,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub86 = true := by decide +kernel

def _p_Chart1_Step11_sub87 : List BankStep := [
  .comb 5391 [(5301,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 2 2)])],
  .comb 5392 [(5302,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 3 2)])],
  .comb 5393 [(4823,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 1 1)])],
  .comb 5394 [(4824,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub87 = true := by decide +kernel

def _p_Chart1_Step11_sub88 : List BankStep := [
  .comb 5395 [(4996,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 3 1)])],
  .comb 5396 [(4997,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 3 1)])],
  .comb 5397 [(4998,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 3 1 2 2 3),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 2 2)])],
  .comb 5398 [(5306,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 3 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub88 = true := by decide +kernel

def _p_Chart1_Step11_sub89 : List BankStep := [
  .comb 5399 [(4871,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 3 1 2 2 2),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 2)])],
  .comb 5400 [(5307,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 1)])],
  .comb 5401 [(5200,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 3 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 2 1),_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 2 2)])],
  .comb 5402 [(5308,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(5288,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub89 = true := by decide +kernel

def _p_Chart1_Step11_sub90 : List BankStep := [
  .comb 5403 [(4803,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 0 1)])],
  .comb 5404 [(5131,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5405 [(5132,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 1)])],
  .comb 5406 [(4737,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub90 = true := by decide +kernel

def _p_Chart1_Step11_sub91 : List BankStep := [
  .comb 5407 [(5280,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 1 2 1)])],
  .comb 5408 [(3190,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5409 [(4738,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 2 1)])],
  .comb 5410 [(4739,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub91 = true := by decide +kernel

def _p_Chart1_Step11_sub92 : List BankStep := [
  .comb 5411 [(4732,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 2 1 1 2 1)])],
  .comb 5412 [(4785,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5413 [(5005,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 2 1 3 1)])],
  .comb 5414 [(4740,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 1 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub92 = true := by decide +kernel

def _p_Chart1_Step11_sub93 : List BankStep := [
  .comb 5415 [(3697,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 3 1)])],
  .comb 5416 [(5007,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 3 1)])],
  .comb 5417 [(4493,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 1 2 1)])],
  .comb 5418 [(5008,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 2 1),_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub93 = true := by decide +kernel

def _p_Chart1_Step11_sub94 : List BankStep := [
  .comb 5419 [(4494,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 1)])],
  .comb 5420 [(5216,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 1 2 3 1)])],
  .comb 5421 [(5328,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 0 1 1 2)])],
  .comb 5422 [(3554,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub94 = true := by decide +kernel

def _p_Chart1_Step11_sub95 : List BankStep := [
  .comb 5423 [(4736,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 3 1)])],
  .comb 5424 [(5009,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 2 1 1 3 1)])],
  .comb 5425 [(5145,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 1 2 2 1 3 1)])],
  .comb 5426 [(5228,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub95 = true := by decide +kernel

def _p_Chart1_Step11_sub96 : List BankStep := [
  .comb 5427 [(4743,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5428 [(5011,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 2 1 2)])],
  .comb 5429 [(4802,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m2 1 2 2 1)])],
  .comb 5430 [(4727,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub96 = true := by decide +kernel

def _p_Chart1_Step11_sub97 : List BankStep := [
  .comb 5431 [(5361,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m2 0 1 1 3)])],
  .comb 5432 [(5153,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 0 1 1 2 2 1)])],
  .comb 5433 [(5154,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 1 2 1 3 1)])],
  .comb 5434 [(5163,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub97 = true := by decide +kernel

def _p_Chart1_Step11_sub98 : List BankStep := [
  .comb 5435 [(5017,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 1)])],
  .comb 5436 [(5020,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 0 (_p_Chart1_Step11_m1 1 1)])],
  .comb 5437 [(5165,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m3 1 2 2 1 3 2)])],
  .comb 5438 [(5166,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub98 = true := by decide +kernel

def _p_Chart1_Step11_sub99 : List BankStep := [
  .comb 5439 [(3117,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m1 1 1)])],
  .comb 5440 [(5021,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 1 (_p_Chart1_Step11_m4 0 1 1 1 2 1 3 2)])],
  .comb 5441 [(5022,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tN 1 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])],
  .comb 5442 [(5023,[_p_Chart1_Step11_tP 1 _p_Chart1_Step11_m0]),(4746,[_p_Chart1_Step11_tP 2 (_p_Chart1_Step11_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step11_sub99 = true := by decide +kernel

def stepChunk11 : List BankStep := _p_Chart1_Step11_sub0 ++ _p_Chart1_Step11_sub1 ++ _p_Chart1_Step11_sub2 ++ _p_Chart1_Step11_sub3 ++ _p_Chart1_Step11_sub4 ++ _p_Chart1_Step11_sub5 ++ _p_Chart1_Step11_sub6 ++ _p_Chart1_Step11_sub7 ++ _p_Chart1_Step11_sub8 ++ _p_Chart1_Step11_sub9 ++ _p_Chart1_Step11_sub10 ++ _p_Chart1_Step11_sub11 ++ _p_Chart1_Step11_sub12 ++ _p_Chart1_Step11_sub13 ++ _p_Chart1_Step11_sub14 ++ _p_Chart1_Step11_sub15 ++ _p_Chart1_Step11_sub16 ++ _p_Chart1_Step11_sub17 ++ _p_Chart1_Step11_sub18 ++ _p_Chart1_Step11_sub19 ++ _p_Chart1_Step11_sub20 ++ _p_Chart1_Step11_sub21 ++ _p_Chart1_Step11_sub22 ++ _p_Chart1_Step11_sub23 ++ _p_Chart1_Step11_sub24 ++ _p_Chart1_Step11_sub25 ++ _p_Chart1_Step11_sub26 ++ _p_Chart1_Step11_sub27 ++ _p_Chart1_Step11_sub28 ++ _p_Chart1_Step11_sub29 ++ _p_Chart1_Step11_sub30 ++ _p_Chart1_Step11_sub31 ++ _p_Chart1_Step11_sub32 ++ _p_Chart1_Step11_sub33 ++ _p_Chart1_Step11_sub34 ++ _p_Chart1_Step11_sub35 ++ _p_Chart1_Step11_sub36 ++ _p_Chart1_Step11_sub37 ++ _p_Chart1_Step11_sub38 ++ _p_Chart1_Step11_sub39 ++ _p_Chart1_Step11_sub40 ++ _p_Chart1_Step11_sub41 ++ _p_Chart1_Step11_sub42 ++ _p_Chart1_Step11_sub43 ++ _p_Chart1_Step11_sub44 ++ _p_Chart1_Step11_sub45 ++ _p_Chart1_Step11_sub46 ++ _p_Chart1_Step11_sub47 ++ _p_Chart1_Step11_sub48 ++ _p_Chart1_Step11_sub49 ++ _p_Chart1_Step11_sub50 ++ _p_Chart1_Step11_sub51 ++ _p_Chart1_Step11_sub52 ++ _p_Chart1_Step11_sub53 ++ _p_Chart1_Step11_sub54 ++ _p_Chart1_Step11_sub55 ++ _p_Chart1_Step11_sub56 ++ _p_Chart1_Step11_sub57 ++ _p_Chart1_Step11_sub58 ++ _p_Chart1_Step11_sub59 ++ _p_Chart1_Step11_sub60 ++ _p_Chart1_Step11_sub61 ++ _p_Chart1_Step11_sub62 ++ _p_Chart1_Step11_sub63 ++ _p_Chart1_Step11_sub64 ++ _p_Chart1_Step11_sub65 ++ _p_Chart1_Step11_sub66 ++ _p_Chart1_Step11_sub67 ++ _p_Chart1_Step11_sub68 ++ _p_Chart1_Step11_sub69 ++ _p_Chart1_Step11_sub70 ++ _p_Chart1_Step11_sub71 ++ _p_Chart1_Step11_sub72 ++ _p_Chart1_Step11_sub73 ++ _p_Chart1_Step11_sub74 ++ _p_Chart1_Step11_sub75 ++ _p_Chart1_Step11_sub76 ++ _p_Chart1_Step11_sub77 ++ _p_Chart1_Step11_sub78 ++ _p_Chart1_Step11_sub79 ++ _p_Chart1_Step11_sub80 ++ _p_Chart1_Step11_sub81 ++ _p_Chart1_Step11_sub82 ++ _p_Chart1_Step11_sub83 ++ _p_Chart1_Step11_sub84 ++ _p_Chart1_Step11_sub85 ++ _p_Chart1_Step11_sub86 ++ _p_Chart1_Step11_sub87 ++ _p_Chart1_Step11_sub88 ++ _p_Chart1_Step11_sub89 ++ _p_Chart1_Step11_sub90 ++ _p_Chart1_Step11_sub91 ++ _p_Chart1_Step11_sub92 ++ _p_Chart1_Step11_sub93 ++ _p_Chart1_Step11_sub94 ++ _p_Chart1_Step11_sub95 ++ _p_Chart1_Step11_sub96 ++ _p_Chart1_Step11_sub97 ++ _p_Chart1_Step11_sub98 ++ _p_Chart1_Step11_sub99

theorem step11_ok : checkStepChunk bank (deg3Guards 1) stepChunk11 = true := by
  unfold stepChunk11 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
