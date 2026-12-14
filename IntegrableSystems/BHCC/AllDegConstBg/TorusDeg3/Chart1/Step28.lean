module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step28_m0 : List (Nat × Nat) := []
private abbrev m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step28_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step28_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step28_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step28_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step28_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step28_sub0 : List BankStep := [
  .comb 7956 [(7759,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 4)])],
  .divGuard 7957 7956 2,
  .divGuard 7958 7957 4,
  .divGuard 7959 7958 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub0 = true := by decide +kernel

def _p_Chart1_Step28_sub1 : List BankStep := [
  .comb 7960 [(7813,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 5 2 1 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 5 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 4 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 4 3 3)])],
  .divGuard 7961 7960 2,
  .divGuard 7962 7961 4,
  .divGuard 7963 7962 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub1 = true := by decide +kernel

def _p_Chart1_Step28_sub2 : List BankStep := [
  .comb 7964 [(7760,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 5 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 4 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 0 1 1 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 0 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 7 2 2 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 1 6 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 6 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 5 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 1 4 2 1 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m2 1 3 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 2 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 1 3 1)])],
  .divGuard 7965 7964 1,
  .divGuard 7966 7965 1,
  .divGuard 7967 7966 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub2 = true := by decide +kernel

def _p_Chart1_Step28_sub3 : List BankStep := [
  .divGuard 7968 7967 4,
  .divGuard 7969 7968 5,
  .comb 7970 [(7761,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 0 2 1 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 0 2 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 3 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 2 3 1)])],
  .divGuard 7971 7970 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub3 = true := by decide +kernel

def _p_Chart1_Step28_sub4 : List BankStep := [
  .divGuard 7972 7971 1,
  .divGuard 7973 7972 2,
  .divGuard 7974 7973 4,
  .divGuard 7975 7974 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub4 = true := by decide +kernel

def _p_Chart1_Step28_sub5 : List BankStep := [
  .comb 7976 [(7762,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 5 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 4 3 4)])],
  .divGuard 7977 7976 2,
  .divGuard 7978 7977 4,
  .divGuard 7979 7978 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub5 = true := by decide +kernel

def _p_Chart1_Step28_sub6 : List BankStep := [
  .comb 7980 [(7763,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 3)])],
  .divGuard 7981 7980 2,
  .divGuard 7982 7981 4,
  .divGuard 7983 7982 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub6 = true := by decide +kernel

def _p_Chart1_Step28_sub7 : List BankStep := [
  .comb 7984 [(7764,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 2 1 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 3)])],
  .divGuard 7985 7984 2,
  .divGuard 7986 7985 4,
  .divGuard 7987 7986 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub7 = true := by decide +kernel

def _p_Chart1_Step28_sub8 : List BankStep := [
  .comb 7988 [(7765,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 2 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 1 3 2)])],
  .divGuard 7989 7988 2,
  .divGuard 7990 7989 4,
  .divGuard 7991 7990 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub8 = true := by decide +kernel

def _p_Chart1_Step28_sub9 : List BankStep := [
  .comb 7992 [(7766,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 3 3 1),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 0 1 1 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 5 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 4 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 2 3 1)])],
  .divGuard 7993 7992 0,
  .divGuard 7994 7993 0,
  .divGuard 7995 7994 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub9 = true := by decide +kernel

def _p_Chart1_Step28_sub10 : List BankStep := [
  .divGuard 7996 7995 4,
  .divGuard 7997 7996 5,
  .comb 7998 [(7767,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 3 1 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 1 3 2)])],
  .divGuard 7999 7998 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub10 = true := by decide +kernel

def _p_Chart1_Step28_sub11 : List BankStep := [
  .divGuard 8000 7999 5,
  .comb 8001 [(7768,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 3 1 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 1 2 1 3 1)])],
  .divGuard 8002 8001 4,
  .divGuard 8003 8002 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub11 = true := by decide +kernel

def _p_Chart1_Step28_sub12 : List BankStep := [
  .comb 8004 [(7769,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 3 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 2 3 2)])],
  .divGuard 8005 8004 2,
  .divGuard 8006 8005 4,
  .divGuard 8007 8006 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub12 = true := by decide +kernel

def _p_Chart1_Step28_sub13 : List BankStep := [
  .comb 8008 [(7770,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 2 3 4)])],
  .divGuard 8009 8008 2,
  .divGuard 8010 8009 4,
  .divGuard 8011 8010 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub13 = true := by decide +kernel

def _p_Chart1_Step28_sub14 : List BankStep := [
  .comb 8012 [(7771,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 1 2 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 0 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 2 3 1)])],
  .divGuard 8013 8012 1,
  .divGuard 8014 8013 1,
  .divGuard 8015 8014 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub14 = true := by decide +kernel

def _p_Chart1_Step28_sub15 : List BankStep := [
  .divGuard 8016 8015 4,
  .divGuard 8017 8016 5,
  .comb 8018 [(7778,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 6 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 6 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 5 3 2)])],
  .divGuard 8019 8018 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub15 = true := by decide +kernel

def _p_Chart1_Step28_sub16 : List BankStep := [
  .divGuard 8020 8019 5,
  .comb 8021 [(7784,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 0 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 5 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 4 3 2)])],
  .divGuard 8022 8021 2,
  .divGuard 8023 8022 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub16 = true := by decide +kernel

def _p_Chart1_Step28_sub17 : List BankStep := [
  .divGuard 8024 8023 5,
  .comb 8025 [(7785,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 3 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 2 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 3 1 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 1 2 3 2)])],
  .divGuard 8026 8025 2,
  .divGuard 8027 8026 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub17 = true := by decide +kernel

def _p_Chart1_Step28_sub18 : List BankStep := [
  .divGuard 8028 8027 5,
  .comb 8029 [(7779,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 6 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 2 1 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 6 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 2 3 3)])],
  .divGuard 8030 8029 2,
  .divGuard 8031 8030 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub18 = true := by decide +kernel

def _p_Chart1_Step28_sub19 : List BankStep := [
  .divGuard 8032 8031 5,
  .comb 8033 [(7780,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 3 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 2 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 0 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 1)])],
  .divGuard 8034 8033 2,
  .divGuard 8035 8034 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub19 = true := by decide +kernel

def _p_Chart1_Step28_sub20 : List BankStep := [
  .divGuard 8036 8035 5,
  .comb 8037 [(7781,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 1 2 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 0 1 1 3 3 1),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 0 1 1 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 5 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 4 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 2 3 1)])],
  .divGuard 8038 8037 0,
  .divGuard 8039 8038 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub20 = true := by decide +kernel

def _p_Chart1_Step28_sub21 : List BankStep := [
  .divGuard 8040 8039 4,
  .divGuard 8041 8040 5,
  .comb 8042 [(7782,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 3 1 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 1 3 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 2)])],
  .divGuard 8043 8042 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub21 = true := by decide +kernel

def _p_Chart1_Step28_sub22 : List BankStep := [
  .divGuard 8044 8043 5,
  .comb 8045 [(7783,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 2 1 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 2 3 1)])],
  .divGuard 8046 8045 4,
  .divGuard 8047 8046 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub22 = true := by decide +kernel

def _p_Chart1_Step28_sub23 : List BankStep := [
  .comb 8048 [(7787,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 2)])],
  .divGuard 8049 8048 4,
  .divGuard 8050 8049 5,
  .comb 8051 [(7788,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 1 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub23 = true := by decide +kernel

def _p_Chart1_Step28_sub24 : List BankStep := [
  .divGuard 8052 8051 4,
  .divGuard 8053 8052 5,
  .comb 8054 [(7786,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 1 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 4 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 1 3 3 3)])],
  .divGuard 8055 8054 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub24 = true := by decide +kernel

def _p_Chart1_Step28_sub25 : List BankStep := [
  .divGuard 8056 8055 4,
  .divGuard 8057 8056 5,
  .comb 8058 [(7792,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 1 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 0 3 1 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 2 1 2 3 1),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m2 0 2 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 0 1 1 3 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 2 3 1)])],
  .divGuard 8059 8058 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub25 = true := by decide +kernel

def _p_Chart1_Step28_sub26 : List BankStep := [
  .divGuard 8060 8059 4,
  .divGuard 8061 8060 5,
  .comb 8062 [(7793,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 3 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 2 3 2)])],
  .divGuard 8063 8062 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub26 = true := by decide +kernel

def _p_Chart1_Step28_sub27 : List BankStep := [
  .divGuard 8064 8063 4,
  .divGuard 8065 8064 5,
  .comb 8066 [(7794,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 1 2 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 0 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 3 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 1 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 5 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 4 3 1)])],
  .divGuard 8067 8066 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub27 = true := by decide +kernel

def _p_Chart1_Step28_sub28 : List BankStep := [
  .divGuard 8068 8067 4,
  .divGuard 8069 8068 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub28 = true := by decide +kernel

def _p_Chart1_Step28_sub29 : List BankStep := [
  .comb 8070 [(7796,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 4 1 6 2 3 3 3),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 4 1 5 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 3 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 4 1 5 2 2 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 4 1 4 2 4 3 4),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 4 1 4 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 3 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 3 2 5 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 4 1 3 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 2 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 2 2 4 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 9 2 5 3 5),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 3 1 8 2 6 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 5 3 6),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 8 2 4 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 7 2 6 3 6),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 4 3 6),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 7 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 8 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 7 3 6),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 6 2 5 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 3 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 6 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 7 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 6 3 6),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 3 1 5 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 5 3 4),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 3 1 4 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 7 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 6 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 8 2 5 3 7),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 8 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 7 2 6 3 7),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 5 3 8),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 7 2 4 3 7),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 2 1 7 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 2 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 7 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 6 2 5 3 7),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 6 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 8),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 6 2 3 3 5),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 2 1 6 2 2 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 6 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 1 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 7 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 7 3 2),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 2 1 5 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 5 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 3),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 5 2 2 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 2 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 5 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 6 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 6 3 2),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 2 1 4 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 8 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 7 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 7 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 6 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 9 2 2 3 4),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 1 1 8 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 8 2 2 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 8 2 1 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 7 2 3 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 7 2 2 3 6),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 1 1 7 2 2 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 7 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 1 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 6 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 6 2 3 3 6),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 1 1 6 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 7),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 6 2 1 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 4 3 4),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 3 3 5),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 2 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 7),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 5 3 2),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 1 1 4 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 3 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 5 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 1 8 2 2 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 7 2 3 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 7 2 2 3 7),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 1 7 2 1 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 6 2 2 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 6 2 1 3 7),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m2 1 4 3 2),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m3 1 3 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 3),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m3 1 2 2 2 3 2),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m3 1 2 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 1 2 3 3 2),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m3 1 1 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 2 3 3 3)])],
  .divGuard 8071 8070 1,
  .divGuard 8072 8071 2,
  .divGuard 8073 8072 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub29 = true := by decide +kernel

def _p_Chart1_Step28_sub30 : List BankStep := [
  .divGuard 8074 8073 5,
  .comb 8075 [(7797,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 5 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 2 1 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 0 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 3 3 2)])],
  .divGuard 8076 8075 2,
  .divGuard 8077 8076 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub30 = true := by decide +kernel

def _p_Chart1_Step28_sub31 : List BankStep := [
  .divGuard 8078 8077 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub31 = true := by decide +kernel

def _p_Chart1_Step28_sub32 : List BankStep := [
  .comb 8079 [(7799,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 6 1 6 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 6 1 5 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 6 1 4 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 6 1 3 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 10 2 5 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 5 1 9 2 4 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 8 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 8 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 7 2 8 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 7 2 3 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 5 1 7 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 6 2 7 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 6 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 6 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 6 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 5 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 5 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 4 2 7 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 4 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 3 2 7 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 3 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 3 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 2 2 6 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 2 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 10 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 9 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 9 2 2 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 8 2 3 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 4 1 8 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 8 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 7 2 7 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 7 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 7 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 4 1 7 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 4 1 7 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 6 2 9 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 6 2 7 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 6 2 6 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 6 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 6 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 6 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 6 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 5 2 8 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 6 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 5 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 5 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 4 1 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 7 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 4 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 3 2 8 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 4 1 3 2 6 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 3 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 3 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 2 2 7 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 2 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 10 2 2 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 9 2 2 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 9 2 1 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 9 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 3 1 8 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 3 1 8 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 8 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 7 2 2 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 7 2 1 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 8 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 7 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 6 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 4 3 6),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 6 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 3 1 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 7 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 6 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 7 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 6 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 6 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 5 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 4 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 3 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 2 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 10 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 9 2 1 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 8 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 7 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 7 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 7 2 3 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 6 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 2 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 5 2 5 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 5 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 1 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 2 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 3 2 7 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 2 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 6 2 5 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 6 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 3 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 1 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 2 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 1 5 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 0 1 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 7 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 6 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 5 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 2 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub32 = true := by decide +kernel

def _p_Chart1_Step28_sub33 : List BankStep := [
  .divGuard 8080 8079 1,
  .divGuard 8081 8080 2,
  .divGuard 8082 8081 4,
  .divGuard 8083 8082 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub33 = true := by decide +kernel

def _p_Chart1_Step28_sub34 : List BankStep := [
  .comb 8084 [(7756,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 6 1 3 2 7 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 6 1 2 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 6 2 9 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 5 2 8 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 4 2 7 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 5 1 3 2 8 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 3 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 5 1 2 2 7 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 4 1 8 2 5 3 2),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 4 1 7 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 7 2 5 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 4 1 7 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 6 2 8 3 5),_p_Chart1_Step28_tP 4 (_p_Chart1_Step28_m4 0 4 1 6 2 7 3 2),_p_Chart1_Step28_tP 5 (_p_Chart1_Step28_m4 0 4 1 6 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 6 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 8 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 7 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 6 3 4),_p_Chart1_Step28_tN 3 (_p_Chart1_Step28_m4 0 4 1 5 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 7 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 4 2 6 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 3 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 3 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 11 2 7 3 4),_p_Chart1_Step28_tP 5 (_p_Chart1_Step28_m4 0 3 1 10 2 8 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 10 2 7 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 10 2 6 3 4),_p_Chart1_Step28_tN 3 (_p_Chart1_Step28_m4 0 3 1 9 2 9 3 4),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 3 1 9 2 7 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 9 2 6 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 9 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 10 3 4),_p_Chart1_Step28_tP 4 (_p_Chart1_Step28_m4 0 3 1 8 2 8 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 6 3 6),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 3 1 8 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 5 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 8 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 9 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 7 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 7 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 6),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 4 3 3),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 3 1 6 2 8 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 7 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 6 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 6 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 4 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 9 3 2),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 3 1 5 2 7 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 6 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 5 2 5 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 8 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 3 2 7 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 10 2 7 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 10 2 6 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 10 2 4 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 9 2 8 3 6),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 9 2 6 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 9 2 5 3 5),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 2 1 9 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 9 2 4 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 9 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 8 2 7 3 6),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 8 2 7 3 2),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 2 1 8 2 6 3 3),_p_Chart1_Step28_tP 6 (_p_Chart1_Step28_m4 0 2 1 8 2 4 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 8 2 4 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 8 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 8 2 3 3 2),_p_Chart1_Step28_tP 5 (_p_Chart1_Step28_m4 0 2 1 7 2 8 3 2),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 2 1 7 2 7 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 7 2 6 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 7 2 5 3 3),_p_Chart1_Step28_tP 5 (_p_Chart1_Step28_m4 0 2 1 7 2 5 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 3 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 7 2 3 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 2 3 2),_p_Chart1_Step28_tN 3 (_p_Chart1_Step28_m4 0 2 1 6 2 9 3 2),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 2 1 6 2 7 3 2),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 2 1 6 2 6 3 3),_p_Chart1_Step28_tN 3 (_p_Chart1_Step28_m4 0 2 1 6 2 6 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 3),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 2 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 10 3 2),_p_Chart1_Step28_tP 4 (_p_Chart1_Step28_m4 0 2 1 5 2 8 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 7 3 1),_p_Chart1_Step28_tP 4 (_p_Chart1_Step28_m4 0 2 1 5 2 5 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 9 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 6 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 2 2 5 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 11 2 4 3 3),_p_Chart1_Step28_tP 5 (_p_Chart1_Step28_m4 0 1 1 10 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 10 2 4 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 10 2 3 3 3),_p_Chart1_Step28_tN 3 (_p_Chart1_Step28_m4 0 1 1 9 2 6 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 9 2 4 3 5),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 1 1 9 2 4 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 9 2 4 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 9 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 8 2 7 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 8 2 5 3 5),_p_Chart1_Step28_tP 4 (_p_Chart1_Step28_m4 0 1 1 8 2 5 3 3),_p_Chart1_Step28_tN 6 (_p_Chart1_Step28_m4 0 1 1 8 2 5 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 8 2 4 3 2),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 1 1 8 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 8 2 2 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 6 3 3),_p_Chart1_Step28_tP 9 (_p_Chart1_Step28_m4 0 1 1 7 2 6 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 4 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 7 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 2 3 5),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m4 0 1 1 6 2 7 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 6 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 0 1 1 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 5 2 8 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 4 2 4 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 1 10 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 10 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 9 2 5 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m3 1 9 2 3 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 9 2 2 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 9 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 8 2 4 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 8 2 3 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 1 8 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 7 2 2 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m3 1 6 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 6 2 1 3 2),_p_Chart1_Step28_tN 6 (_p_Chart1_Step28_m3 1 5 2 3 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 5 2 2 3 2),_p_Chart1_Step28_tP 9 (_p_Chart1_Step28_m3 1 4 2 4 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 4 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 4 2 1 3 2),_p_Chart1_Step28_tN 4 (_p_Chart1_Step28_m3 1 3 2 5 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 2 2 6 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub34 = true := by decide +kernel

def _p_Chart1_Step28_sub35 : List BankStep := [
  .divGuard 8085 8084 1,
  .divGuard 8086 8085 2,
  .divGuard 8087 8086 4,
  .divGuard 8088 8087 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub35 = true := by decide +kernel

def _p_Chart1_Step28_sub36 : List BankStep := [
  .comb 8089 [(7801,[_p_Chart1_Step28_tP 1 _p_Chart1_Step28_m0]),(7822,[_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 5 2 3 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 4 1 4 2 5 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 4 1 4 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 4 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 3 2 6 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 4 1 3 2 5 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 4 1 3 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 4 1 2 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 6 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 8 2 5 3 5),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 7 2 7 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 3 1 7 2 6 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 5 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 7 2 4 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 8 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 6 2 7 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 6 2 6 3 4),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 3 1 6 2 5 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 6 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 7 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 5 2 6 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 5 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 5 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 4 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 7 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 3 1 3 2 4 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 6 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 3 1 2 2 5 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 6 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 5 3 7),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 7 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 5 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 7),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 6 2 4 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 6 2 3 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 2 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 6 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 6 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 3 3 1),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 5 2 2 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 7 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 8 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 7 3 3),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 6 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 7 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 6 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 8 2 3 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 8 2 2 3 4),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 7 2 4 3 3),_p_Chart1_Step28_tN 1 (_p_Chart1_Step28_m4 0 1 1 7 2 3 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 2 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 7 2 1 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 5 3 3),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 4 3 4),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 3 3 5),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 6 2 3 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 6),_p_Chart1_Step28_tP 2 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 6 2 2 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 4 3 3),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 1 1 5 2 4 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m4 0 1 1 5 2 3 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 2 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m4 0 1 1 5 2 1 3 6),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 1 1 4 2 5 3 1),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m4 0 1 1 4 2 4 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 6 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m4 0 1 1 3 2 5 3 2),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 7 2 3 3 5),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 7 2 2 3 6),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 6 2 2 3 5),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m3 1 6 2 1 3 6),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m3 1 3 2 1 3 1),_p_Chart1_Step28_tN 0 (_p_Chart1_Step28_m2 1 3 3 2),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m3 1 2 2 2 3 1),_p_Chart1_Step28_tP 3 (_p_Chart1_Step28_m3 1 2 2 1 3 2),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m3 1 1 2 3 3 1),_p_Chart1_Step28_tN 2 (_p_Chart1_Step28_m3 1 1 2 2 3 2),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 2 4 3 1),_p_Chart1_Step28_tP 1 (_p_Chart1_Step28_m2 2 3 3 2)])],
  .divGuard 8090 8089 1,
  .divGuard 8091 8090 2,
  .divGuard 8092 8091 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub36 = true := by decide +kernel

def _p_Chart1_Step28_sub37 : List BankStep := [
  .divGuard 8093 8092 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step28_sub37 = true := by decide +kernel

def stepChunk28 : List BankStep := _p_Chart1_Step28_sub0 ++ _p_Chart1_Step28_sub1 ++ _p_Chart1_Step28_sub2 ++ _p_Chart1_Step28_sub3 ++ _p_Chart1_Step28_sub4 ++ _p_Chart1_Step28_sub5 ++ _p_Chart1_Step28_sub6 ++ _p_Chart1_Step28_sub7 ++ _p_Chart1_Step28_sub8 ++ _p_Chart1_Step28_sub9 ++ _p_Chart1_Step28_sub10 ++ _p_Chart1_Step28_sub11 ++ _p_Chart1_Step28_sub12 ++ _p_Chart1_Step28_sub13 ++ _p_Chart1_Step28_sub14 ++ _p_Chart1_Step28_sub15 ++ _p_Chart1_Step28_sub16 ++ _p_Chart1_Step28_sub17 ++ _p_Chart1_Step28_sub18 ++ _p_Chart1_Step28_sub19 ++ _p_Chart1_Step28_sub20 ++ _p_Chart1_Step28_sub21 ++ _p_Chart1_Step28_sub22 ++ _p_Chart1_Step28_sub23 ++ _p_Chart1_Step28_sub24 ++ _p_Chart1_Step28_sub25 ++ _p_Chart1_Step28_sub26 ++ _p_Chart1_Step28_sub27 ++ _p_Chart1_Step28_sub28 ++ _p_Chart1_Step28_sub29 ++ _p_Chart1_Step28_sub30 ++ _p_Chart1_Step28_sub31 ++ _p_Chart1_Step28_sub32 ++ _p_Chart1_Step28_sub33 ++ _p_Chart1_Step28_sub34 ++ _p_Chart1_Step28_sub35 ++ _p_Chart1_Step28_sub36 ++ _p_Chart1_Step28_sub37

theorem step28_ok : checkStepChunk bank (deg3Guards 1) stepChunk28 = true := by
  unfold stepChunk28 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
