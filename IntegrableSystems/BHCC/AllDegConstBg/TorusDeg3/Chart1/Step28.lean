import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

private abbrev m0 : List (Nat × Nat) := []
private abbrev m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
private abbrev m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
private abbrev m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
private abbrev m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
private abbrev tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
private abbrev tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

private def sub0 : List BankStep := [
  .comb 7956 [(7759,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 4 2 4 3 5),tN 0 (m4 0 2 1 3 2 3 3 5),tN 0 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 1 2 3 4),tP 1 (m3 1 4 2 1 3 4),tN 0 (m2 1 3 3 4)])],
  .divGuard 7957 7956 2,
  .divGuard 7958 7957 4,
  .divGuard 7959 7958 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7960 [(7813,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 5 2 4 3 6),tN 0 (m4 0 2 1 5 2 4 3 4),tN 0 (m4 0 2 1 4 2 3 3 6),tP 1 (m4 0 2 1 4 2 3 3 4),tN 0 (m4 0 2 1 2 2 5 3 4),tP 1 (m4 0 2 1 2 2 5 3 2),tP 1 (m4 0 2 1 1 2 4 3 4),tN 0 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 1 1 4 2 1 3 5),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m3 0 1 1 3 3 5),tN 0 (m3 0 1 1 3 3 3),tP 1 (m3 1 5 2 1 3 5),tN 0 (m3 1 5 2 1 3 3),tN 0 (m2 1 4 3 5),tP 1 (m2 1 4 3 3)])],
  .divGuard 7961 7960 2,
  .divGuard 7962 7961 4,
  .divGuard 7963 7962 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7964 [(7760,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 7 2 5 3 4),tP 2 (m4 0 2 1 6 2 4 3 4),tN 0 (m4 0 2 1 5 2 3 3 4),tP 1 (m4 0 2 1 5 2 3 3 2),tN 1 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 6 2 2 3 3),tN 1 (m4 0 1 1 5 2 1 3 3),tN 0 (m4 0 1 1 5 2 1 3 1),tP 1 (m3 0 1 1 4 3 3),tP 1 (m3 0 1 1 4 3 1),tP 2 (m4 0 1 1 3 2 1 3 1),tN 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 0 1 3 1),tN 0 (m3 1 7 2 2 3 3),tP 2 (m3 1 6 2 1 3 3),tP 1 (m3 1 6 2 1 3 1),tN 0 (m2 1 5 3 3),tN 0 (m2 1 5 3 1),tN 1 (m3 1 4 2 1 3 1),tP 2 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1),tN 0 (m2 1 1 3 1)])],
  .divGuard 7965 7964 1,
  .divGuard 7966 7965 1,
  .divGuard 7967 7966 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 7968 7967 4,
  .divGuard 7969 7968 5,
  .comb 7970 [(7761,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 4 2 2 3 2),tP 1 (m4 0 3 1 3 2 1 3 2),tP 2 (m4 0 2 1 3 2 1 3 1),tN 1 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m2 0 2 3 1),tP 1 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 1 3 2 1 3 1),tP 1 (m2 1 2 3 1)])],
  .divGuard 7971 7970 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 7972 7971 1,
  .divGuard 7973 7972 2,
  .divGuard 7974 7973 4,
  .divGuard 7975 7974 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 7976 [(7762,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 5 2 4 3 5),tN 0 (m4 0 2 1 4 2 3 3 5),tN 0 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 4 2 1 3 4),tP 1 (m3 0 1 1 3 3 4),tP 1 (m3 1 5 2 1 3 4),tN 0 (m2 1 4 3 4)])],
  .divGuard 7977 7976 2,
  .divGuard 7978 7977 4,
  .divGuard 7979 7978 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 7980 [(7763,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 4 2 4 3 4),tN 0 (m4 0 2 1 3 2 3 3 4),tN 0 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 0 1 1 2 3 3),tP 1 (m3 1 4 2 1 3 3),tN 0 (m2 1 3 3 3)])],
  .divGuard 7981 7980 2,
  .divGuard 7982 7981 4,
  .divGuard 7983 7982 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 7984 [(7764,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 5 2 4 3 4),tP 1 (m4 0 3 1 4 2 3 3 4),tP 1 (m4 0 3 1 3 2 4 3 2),tN 0 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 2 1 4 2 4 3 4),tP 1 (m4 0 2 1 4 2 1 3 3),tN 0 (m4 0 2 1 3 2 3 3 4),tN 0 (m3 0 2 1 3 3 3),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 1 1 5 2 1 3 3),tP 1 (m3 0 1 1 4 3 3),tN 0 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 0 1 1 2 3 3),tP 1 (m3 1 4 2 1 3 3),tN 0 (m2 1 3 3 3)])],
  .divGuard 7985 7984 2,
  .divGuard 7986 7985 4,
  .divGuard 7987 7986 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 7988 [(7765,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 4 2 4 3 5),tN 0 (m4 0 2 1 3 2 3 3 5),tN 0 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 1 2 3 4),tP 1 (m3 1 4 2 1 3 4),tN 0 (m2 1 3 3 4),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 1 3 2)])],
  .divGuard 7989 7988 2,
  .divGuard 7990 7989 4,
  .divGuard 7991 7990 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 7992 [(7766,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 3 2 3 3 2),tP 2 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 3 1 1 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m3 0 1 1 3 3 1),tN 2 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 1 3 1),tN 0 (m3 1 5 2 1 3 1),tP 1 (m2 1 4 3 1),tP 1 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 1)])],
  .divGuard 7993 7992 0,
  .divGuard 7994 7993 0,
  .divGuard 7995 7994 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .divGuard 7996 7995 4,
  .divGuard 7997 7996 5,
  .comb 7998 [(7767,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 2 2 1 3 2),tP 1 (m3 0 3 1 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 1 3 2)])],
  .divGuard 7999 7998 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .divGuard 8000 7999 5,
  .comb 8001 [(7768,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 2 2 5 3 2),tN 0 (m4 0 3 1 2 2 4 3 3),tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 4 3 2),tP 1 (m4 0 3 1 1 2 3 3 3),tP 1 (m3 0 3 1 1 3 2),tP 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .divGuard 8002 8001 4,
  .divGuard 8003 8002 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 8004 [(7769,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 3 2 4 3 5),tN 0 (m4 0 2 1 3 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 5),tP 1 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 1 1 2 2 1 3 4),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 0 1 1 1 3 4),tN 0 (m3 0 1 1 1 3 2),tP 1 (m3 1 3 2 1 3 4),tN 0 (m3 1 3 2 1 3 2),tN 0 (m2 1 2 3 4),tP 1 (m2 1 2 3 2)])],
  .divGuard 8005 8004 2,
  .divGuard 8006 8005 4,
  .divGuard 8007 8006 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 8008 [(7770,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 2 2 4 3 3),tN 0 (m4 0 3 1 1 2 3 3 3),tN 0 (m4 0 2 1 3 2 4 3 5),tP 1 (m4 0 2 1 2 2 3 3 5),tP 1 (m4 0 1 1 2 2 1 3 4),tN 0 (m3 0 1 1 1 3 4),tN 0 (m3 1 3 2 1 3 4),tP 1 (m2 1 2 3 4)])],
  .divGuard 8009 8008 2,
  .divGuard 8010 8009 4,
  .divGuard 8011 8010 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 8012 [(7771,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 4 2 4 3 2),tP 1 (m4 0 3 1 4 2 2 3 2),tP 1 (m4 0 3 1 3 2 3 3 2),tN 0 (m4 0 3 1 3 2 1 3 2),tN 0 (m4 0 2 1 3 2 1 3 1),tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m2 0 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 1 1 3 1),tP 1 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 1)])],
  .divGuard 8013 8012 1,
  .divGuard 8014 8013 1,
  .divGuard 8015 8014 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .divGuard 8016 8015 4,
  .divGuard 8017 8016 5,
  .comb 8018 [(7778,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 4 2 3 3 5),tP 1 (m4 0 2 1 4 2 3 3 3),tP 2 (m4 0 2 1 3 2 4 3 5),tN 1 (m4 0 2 1 3 2 4 3 3),tP 1 (m4 0 2 1 3 2 2 3 5),tN 0 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 2 2 6 3 4),tP 1 (m4 0 2 1 2 2 6 3 2),tN 1 (m4 0 2 1 2 2 3 3 5),tP 2 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 1 2 5 3 4),tN 0 (m4 0 2 1 1 2 5 3 2)])],
  .divGuard 8019 8018 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .divGuard 8020 8019 5,
  .comb 8021 [(7784,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 1 2 3 3 3),tP 1 (m4 0 2 1 5 2 4 3 3),tN 0 (m4 0 2 1 4 2 3 3 3),tP 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m2 0 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 2),tP 1 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 0 1 1 1 3 2),tP 1 (m3 1 5 2 1 3 2),tN 0 (m2 1 4 3 2)])],
  .divGuard 8022 8021 2,
  .divGuard 8023 8022 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .divGuard 8024 8023 5,
  .comb 8025 [(7785,[tP 1 m0]),(7822,[tN 0 (m4 0 4 1 3 2 4 3 3),tP 1 (m4 0 4 1 2 2 3 3 3),tP 1 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 3 3 3),tN 0 (m3 0 3 1 1 3 2),tN 0 (m4 0 2 1 3 2 1 3 2),tP 1 (m3 0 2 1 2 3 2)])],
  .divGuard 8026 8025 2,
  .divGuard 8027 8026 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .divGuard 8028 8027 5,
  .comb 8029 [(7779,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 5 2 4 3 6),tP 1 (m4 0 3 1 4 2 3 3 6),tP 1 (m4 0 3 1 2 2 5 3 4),tN 0 (m4 0 3 1 1 2 4 3 4),tP 1 (m4 0 2 1 4 2 6 3 4),tN 0 (m4 0 2 1 4 2 4 3 4),tP 1 (m4 0 2 1 4 2 4 3 2),tP 1 (m4 0 2 1 4 2 1 3 5),tP 1 (m4 0 2 1 3 2 5 3 4),tN 1 (m4 0 2 1 3 2 5 3 2),tP 1 (m4 0 2 1 3 2 3 3 4),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m3 0 2 1 3 3 5),tN 0 (m4 0 2 1 2 2 6 3 4),tN 1 (m4 0 2 1 2 2 4 3 4),tP 2 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 1 2 5 3 4),tN 0 (m4 0 1 1 5 2 1 3 5),tP 1 (m3 0 1 1 4 3 5),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m3 0 1 1 2 3 3),tP 1 (m4 0 1 1 1 2 1 3 3),tP 1 (m3 1 4 2 3 3 3),tN 0 (m3 1 3 2 2 3 3)])],
  .divGuard 8030 8029 2,
  .divGuard 8031 8030 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .divGuard 8032 8031 5,
  .comb 8033 [(7780,[tP 1 m0]),(7822,[tP 1 (m4 0 4 1 3 2 5 3 4),tN 0 (m4 0 4 1 2 2 4 3 4),tN 0 (m4 0 3 1 4 2 5 3 4),tP 1 (m4 0 3 1 3 2 4 3 4),tN 0 (m4 0 3 1 2 2 5 3 2),tP 1 (m4 0 3 1 2 2 3 3 2),tN 0 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 3),tP 2 (m4 0 2 1 3 2 2 3 3),tN 1 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 1),tN 0 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 0 1 1 2 3 1),tP 2 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 0 1 3 1),tP 1 (m3 1 4 2 1 3 1),tN 0 (m2 1 3 3 1)])],
  .divGuard 8034 8033 2,
  .divGuard 8035 8034 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .divGuard 8036 8035 5,
  .comb 8037 [(7781,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 3 1 3 2 3 3 2),tN 0 (m4 0 3 1 2 2 4 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 1),tP 1 (m3 0 2 1 2 3 1),tP 2 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tN 1 (m3 0 1 1 3 3 1),tN 2 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 1 3 1),tN 0 (m3 1 5 2 1 3 1),tP 1 (m2 1 4 3 1),tP 1 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 1)])],
  .divGuard 8038 8037 0,
  .divGuard 8039 8038 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .divGuard 8040 8039 4,
  .divGuard 8041 8040 5,
  .comb 8042 [(7782,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 5 2 4 3 5),tN 0 (m4 0 3 1 4 2 3 3 5),tN 0 (m4 0 3 1 3 2 4 3 3),tN 0 (m4 0 3 1 3 2 2 3 3),tP 1 (m4 0 3 1 3 2 1 3 4),tP 1 (m4 0 3 1 2 2 3 3 3),tP 1 (m4 0 3 1 2 2 1 3 3),tN 0 (m3 0 3 1 2 3 4),tP 1 (m4 0 2 1 4 2 5 3 2),tN 1 (m4 0 2 1 4 2 4 3 3),tP 1 (m4 0 2 1 4 2 3 3 4),tN 0 (m4 0 2 1 4 2 1 3 4),tN 0 (m4 0 2 1 3 2 4 3 2),tP 2 (m4 0 2 1 3 2 3 3 3),tN 0 (m4 0 2 1 3 2 2 3 4),tP 1 (m3 0 2 1 3 3 4),tP 2 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 4),tN 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 2 3 4),tP 1 (m4 0 1 1 5 2 1 3 4),tN 0 (m3 0 1 1 4 3 4),tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .divGuard 8043 8042 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .divGuard 8044 8043 5,
  .comb 8045 [(7783,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 5 2 4 3 4),tP 1 (m4 0 3 1 4 2 3 3 4),tP 1 (m4 0 3 1 3 2 4 3 2),tN 0 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 2 1 4 2 4 3 2),tN 0 (m4 0 2 1 4 2 3 3 3),tP 1 (m4 0 2 1 4 2 1 3 3),tN 0 (m4 0 2 1 3 2 3 3 2),tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m3 0 2 1 3 3 3),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 1 1 5 2 1 3 3),tP 1 (m3 0 1 1 4 3 3),tP 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .divGuard 8046 8045 4,
  .divGuard 8047 8046 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 8048 [(7787,[tP 1 m0]),(7822,[tP 1 (m4 0 1 1 2 2 1 3 4),tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 1 3 4),tP 1 (m3 0 1 1 1 3 2)])],
  .divGuard 8049 8048 4,
  .divGuard 8050 8049 5,
  .comb 8051 [(7788,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 2 2 3 3 4),tP 1 (m4 0 3 1 1 2 3 3 3),tN 0 (m4 0 3 1 1 2 2 3 4),tP 1 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .divGuard 8052 8051 4,
  .divGuard 8053 8052 5,
  .comb 8054 [(7786,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 5 2 4 3 4),tN 0 (m4 0 3 1 4 2 3 3 4),tN 0 (m4 0 3 1 2 2 5 3 2),tP 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m4 0 2 1 4 2 4 3 4),tN 0 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 3 2 3 3 4),tP 1 (m3 0 2 1 3 3 3),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 1 1 5 2 1 3 3),tN 0 (m3 0 1 1 4 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m3 0 1 1 2 3 3),tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 4 2 1 3 3),tP 1 (m2 1 3 3 3)])],
  .divGuard 8055 8054 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .divGuard 8056 8055 4,
  .divGuard 8057 8056 5,
  .comb 8058 [(7792,[tP 1 m0]),(7822,[tN 0 (m4 0 4 1 2 2 5 3 2),tP 1 (m4 0 4 1 1 2 4 3 2),tP 1 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 3 1 3 2 3 3 2),tN 0 (m4 0 3 1 2 2 4 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tP 2 (m4 0 3 1 2 2 1 3 1),tN 1 (m3 0 3 1 1 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m3 0 2 1 2 3 1),tN 2 (m4 0 2 1 1 2 1 3 1),tP 2 (m2 0 2 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tP 2 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 1 1 3 1),tP 1 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 1)])],
  .divGuard 8059 8058 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .divGuard 8060 8059 4,
  .divGuard 8061 8060 5,
  .comb 8062 [(7793,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 1 2 3 3 3),tP 1 (m4 0 2 1 3 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 0 1 1 1 3 2),tP 1 (m3 1 3 2 1 3 2),tN 0 (m2 1 2 3 2)])],
  .divGuard 8063 8062 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .divGuard 8064 8063 4,
  .divGuard 8065 8064 5,
  .comb 8066 [(7794,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 3 2 5 3 2),tP 1 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 3 1 2 2 4 3 2),tN 0 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 1),tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m2 0 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1),tP 1 (m3 0 1 1 3 3 1),tP 2 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1),tP 1 (m3 1 5 2 1 3 1),tN 0 (m2 1 4 3 1)])],
  .divGuard 8067 8066 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .divGuard 8068 8067 4,
  .divGuard 8069 8068 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 8070 [(7796,[tP 1 m0]),(7822,[tP 2 (m4 0 4 1 6 2 3 3 3),tN 2 (m4 0 4 1 5 2 4 3 3),tN 0 (m4 0 4 1 5 2 3 3 4),tN 1 (m4 0 4 1 5 2 2 3 3),tP 2 (m4 0 4 1 4 2 4 3 4),tP 3 (m4 0 4 1 4 2 3 3 3),tP 1 (m4 0 4 1 4 2 2 3 4),tP 1 (m4 0 4 1 3 2 6 3 3),tN 0 (m4 0 4 1 3 2 5 3 4),tN 1 (m4 0 4 1 3 2 3 3 4),tN 0 (m4 0 4 1 2 2 5 3 3),tP 1 (m4 0 4 1 2 2 4 3 4),tN 1 (m4 0 3 1 9 2 5 3 5),tP 3 (m4 0 3 1 8 2 6 3 5),tP 1 (m4 0 3 1 8 2 5 3 6),tP 2 (m4 0 3 1 8 2 4 3 5),tN 1 (m4 0 3 1 7 2 6 3 6),tN 2 (m4 0 3 1 7 2 5 3 5),tN 0 (m4 0 3 1 7 2 4 3 6),tP 2 (m4 0 3 1 7 2 3 3 3),tN 0 (m4 0 3 1 6 2 8 3 5),tP 1 (m4 0 3 1 6 2 7 3 6),tP 2 (m4 0 3 1 6 2 5 3 6),tN 0 (m4 0 3 1 6 2 4 3 3),tN 0 (m4 0 3 1 6 2 3 3 4),tN 1 (m4 0 3 1 6 2 2 3 3),tP 1 (m4 0 3 1 5 2 7 3 5),tN 0 (m4 0 3 1 5 2 6 3 6),tN 2 (m4 0 3 1 5 2 5 3 3),tP 1 (m4 0 3 1 5 2 4 3 4),tP 1 (m4 0 3 1 5 2 3 3 3),tP 1 (m4 0 3 1 5 2 2 3 4),tP 1 (m4 0 3 1 4 2 6 3 3),tP 1 (m4 0 3 1 4 2 5 3 4),tP 3 (m4 0 3 1 4 2 4 3 3),tN 0 (m4 0 3 1 4 2 3 3 4),tP 1 (m4 0 3 1 3 2 7 3 3),tN 0 (m4 0 3 1 3 2 6 3 4),tN 0 (m4 0 3 1 3 2 5 3 3),tN 0 (m4 0 3 1 3 2 4 3 4),tN 0 (m4 0 3 1 2 2 6 3 3),tP 1 (m4 0 3 1 2 2 5 3 4),tP 2 (m4 0 2 1 8 2 5 3 7),tP 2 (m4 0 2 1 8 2 2 3 4),tP 1 (m4 0 2 1 7 2 6 3 7),tN 0 (m4 0 2 1 7 2 5 3 8),tN 1 (m4 0 2 1 7 2 4 3 7),tN 2 (m4 0 2 1 7 2 3 3 4),tN 0 (m4 0 2 1 7 2 2 3 5),tN 1 (m4 0 2 1 7 2 1 3 4),tN 0 (m4 0 2 1 6 2 5 3 7),tN 1 (m4 0 2 1 6 2 5 3 3),tP 1 (m4 0 2 1 6 2 4 3 8),tP 2 (m4 0 2 1 6 2 3 3 5),tP 3 (m4 0 2 1 6 2 2 3 4),tN 1 (m4 0 2 1 6 2 2 3 2),tP 1 (m4 0 2 1 6 2 1 3 5),tN 0 (m4 0 2 1 5 2 7 3 4),tP 1 (m4 0 2 1 5 2 7 3 2),tP 3 (m4 0 2 1 5 2 6 3 3),tP 1 (m4 0 2 1 5 2 5 3 6),tP 1 (m4 0 2 1 5 2 5 3 4),tN 0 (m4 0 2 1 5 2 4 3 5),tP 2 (m4 0 2 1 5 2 4 3 3),tP 3 (m4 0 2 1 5 2 3 3 2),tN 1 (m4 0 2 1 5 2 2 3 5),tP 1 (m4 0 2 1 5 2 2 3 3),tP 2 (m4 0 2 1 5 2 1 3 2),tN 0 (m4 0 2 1 4 2 6 3 4),tN 0 (m4 0 2 1 4 2 6 3 2),tN 2 (m4 0 2 1 4 2 5 3 3),tN 0 (m4 0 2 1 4 2 4 3 6),tN 0 (m4 0 2 1 4 2 4 3 4),tP 1 (m4 0 2 1 4 2 3 3 5),tN 1 (m4 0 2 1 4 2 3 3 3),tN 2 (m4 0 2 1 4 2 2 3 2),tN 0 (m4 0 2 1 4 2 1 3 3),tN 0 (m4 0 2 1 3 2 8 3 3),tP 1 (m4 0 2 1 3 2 7 3 4),tP 2 (m4 0 2 1 3 2 5 3 4),tN 0 (m4 0 2 1 3 2 5 3 2),tP 1 (m4 0 2 1 3 2 4 3 3),tP 2 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 2 2 7 3 3),tN 0 (m4 0 2 1 2 2 6 3 4),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 3 3 3),tN 1 (m4 0 1 1 9 2 2 3 4),tP 3 (m4 0 1 1 8 2 3 3 4),tP 1 (m4 0 1 1 8 2 2 3 5),tP 2 (m4 0 1 1 8 2 1 3 4),tN 1 (m4 0 1 1 7 2 3 3 5),tN 1 (m4 0 1 1 7 2 2 3 6),tN 2 (m4 0 1 1 7 2 2 3 4),tP 2 (m4 0 1 1 7 2 2 3 2),tN 0 (m4 0 1 1 7 2 1 3 5),tN 0 (m4 0 1 1 6 2 5 3 4),tP 1 (m4 0 1 1 6 2 4 3 5),tN 0 (m4 0 1 1 6 2 3 3 6),tN 4 (m4 0 1 1 6 2 3 3 2),tP 1 (m4 0 1 1 6 2 2 3 7),tP 2 (m4 0 1 1 6 2 2 3 5),tN 0 (m4 0 1 1 6 2 2 3 3),tP 2 (m4 0 1 1 6 2 1 3 6),tP 1 (m4 0 1 1 5 2 4 3 4),tP 3 (m4 0 1 1 5 2 4 3 2),tN 0 (m4 0 1 1 5 2 3 3 5),tP 3 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 5 2 2 3 6),tN 0 (m4 0 1 1 5 2 1 3 7),tP 1 (m4 0 1 1 4 2 5 3 2),tN 2 (m4 0 1 1 4 2 4 3 3),tN 0 (m4 0 1 1 3 2 6 3 2),tP 1 (m4 0 1 1 3 2 5 3 3),tP 2 (m3 1 8 2 2 3 6),tP 1 (m3 1 7 2 3 3 6),tN 0 (m3 1 7 2 2 3 7),tN 1 (m3 1 7 2 1 3 6),tN 0 (m3 1 6 2 2 3 6),tP 1 (m3 1 6 2 1 3 7),tP 2 (m2 1 4 3 2),tN 4 (m3 1 3 2 1 3 2),tN 0 (m2 1 3 3 3),tP 3 (m3 1 2 2 2 3 2),tP 3 (m3 1 2 2 1 3 3),tP 1 (m3 1 1 2 3 3 2),tN 2 (m3 1 1 2 2 3 3),tN 0 (m2 2 4 3 2),tP 1 (m2 2 3 3 3)])],
  .divGuard 8071 8070 1,
  .divGuard 8072 8071 2,
  .divGuard 8073 8072 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .divGuard 8074 8073 5,
  .comb 8075 [(7797,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 5 2 5 3 5),tN 0 (m4 0 3 1 4 2 4 3 5),tN 0 (m4 0 3 1 3 2 3 3 3),tN 0 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 3 3 3),tN 0 (m4 0 2 1 4 2 2 3 4),tP 1 (m4 0 2 1 3 2 5 3 2),tN 0 (m4 0 2 1 3 2 4 3 3),tP 1 (m4 0 2 1 3 2 1 3 4),tP 1 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 3 3 3),tN 0 (m3 0 2 1 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m2 0 2 3 2),tP 1 (m4 0 1 1 5 2 2 3 4),tN 0 (m4 0 1 1 4 2 1 3 4),tN 0 (m4 0 1 1 4 2 1 3 2),tP 1 (m3 0 1 1 3 3 2)])],
  .divGuard 8076 8075 2,
  .divGuard 8077 8076 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .divGuard 8078 8077 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 8079 [(7799,[tP 1 m0]),(7822,[tP 1 (m4 0 6 1 6 2 2 3 3),tN 0 (m4 0 6 1 5 2 1 3 3),tN 0 (m4 0 6 1 4 2 6 3 3),tP 1 (m4 0 6 1 3 2 5 3 3),tP 1 (m4 0 5 1 10 2 5 3 5),tN 1 (m4 0 5 1 9 2 4 3 5),tP 1 (m4 0 5 1 8 2 3 3 5),tN 0 (m4 0 5 1 8 2 3 3 3),tP 1 (m4 0 5 1 7 2 8 3 5),tN 0 (m4 0 5 1 7 2 3 3 2),tP 2 (m4 0 5 1 7 2 2 3 3),tN 0 (m4 0 5 1 6 2 7 3 5),tP 1 (m4 0 5 1 6 2 3 3 3),tP 1 (m4 0 5 1 6 2 2 3 2),tN 0 (m4 0 5 1 6 2 1 3 3),tN 0 (m4 0 5 1 5 2 6 3 3),tN 0 (m4 0 5 1 5 2 2 3 3),tN 0 (m4 0 5 1 4 2 7 3 3),tP 1 (m4 0 5 1 4 2 5 3 3),tP 1 (m4 0 5 1 3 2 7 3 4),tP 1 (m4 0 5 1 3 2 6 3 3),tN 0 (m4 0 5 1 3 2 5 3 4),tN 0 (m4 0 5 1 2 2 6 3 4),tP 1 (m4 0 5 1 2 2 4 3 4),tP 1 (m4 0 4 1 10 2 5 3 4),tN 0 (m4 0 4 1 9 2 4 3 4),tN 0 (m4 0 4 1 9 2 2 3 4),tN 0 (m4 0 4 1 8 2 3 3 2),tP 2 (m4 0 4 1 8 2 1 3 4),tP 1 (m4 0 4 1 8 2 1 3 2),tP 1 (m4 0 4 1 7 2 7 3 5),tN 0 (m4 0 4 1 7 2 4 3 2),tP 1 (m4 0 4 1 7 2 2 3 2),tN 0 (m3 0 4 1 7 3 4),tN 0 (m3 0 4 1 7 3 2),tN 0 (m4 0 4 1 6 2 9 3 6),tP 1 (m4 0 4 1 6 2 7 3 6),tN 0 (m4 0 4 1 6 2 6 3 5),tN 0 (m4 0 4 1 6 2 5 3 4),tP 1 (m4 0 4 1 6 2 3 3 2),tN 0 (m4 0 4 1 6 2 2 3 3),tN 0 (m4 0 4 1 6 2 1 3 2),tP 1 (m4 0 4 1 5 2 8 3 6),tN 0 (m4 0 4 1 5 2 6 3 6),tN 0 (m4 0 4 1 5 2 5 3 3),tP 1 (m4 0 4 1 5 2 4 3 4),tP 1 (m4 0 4 1 5 2 1 3 3),tP 1 (m3 0 4 1 5 3 2),tP 1 (m4 0 4 1 4 2 7 3 4),tP 1 (m4 0 4 1 4 2 6 3 3),tN 0 (m4 0 4 1 4 2 5 3 4),tP 1 (m4 0 4 1 4 2 5 3 2),tP 1 (m4 0 4 1 4 2 4 3 3),tP 1 (m4 0 4 1 3 2 8 3 4),tN 1 (m4 0 4 1 3 2 6 3 4),tN 0 (m4 0 4 1 3 2 5 3 3),tP 1 (m4 0 4 1 3 2 4 3 4),tN 0 (m4 0 4 1 3 2 4 3 2),tN 0 (m4 0 4 1 2 2 7 3 4),tP 1 (m4 0 4 1 2 2 5 3 4),tP 1 (m4 0 3 1 10 2 2 3 4),tN 0 (m4 0 3 1 9 2 2 3 3),tN 1 (m4 0 3 1 9 2 1 3 4),tN 0 (m4 0 3 1 9 2 1 3 2),tP 1 (m4 0 3 1 8 2 1 3 3),tP 1 (m3 0 3 1 8 3 4),tP 1 (m3 0 3 1 8 3 2),tN 0 (m4 0 3 1 7 2 8 3 5),tN 0 (m4 0 3 1 7 2 5 3 6),tP 1 (m4 0 3 1 7 2 5 3 4),tP 1 (m4 0 3 1 7 2 5 3 2),tP 1 (m4 0 3 1 7 2 2 3 1),tP 1 (m4 0 3 1 7 2 1 3 2),tN 0 (m4 0 3 1 6 2 8 3 6),tP 1 (m4 0 3 1 6 2 7 3 5),tP 1 (m4 0 3 1 6 2 6 3 6),tP 1 (m4 0 3 1 6 2 4 3 6),tN 1 (m4 0 3 1 6 2 4 3 4),tN 0 (m4 0 3 1 6 2 4 3 2),tN 0 (m4 0 3 1 6 2 1 3 1),tN 0 (m3 0 3 1 6 3 2),tP 1 (m4 0 3 1 5 2 7 3 6),tP 1 (m4 0 3 1 5 2 6 3 5),tP 1 (m4 0 3 1 5 2 6 3 3),tN 0 (m4 0 3 1 5 2 5 3 4),tN 0 (m4 0 3 1 5 2 5 3 2),tN 0 (m4 0 3 1 5 2 4 3 5),tP 1 (m4 0 3 1 5 2 3 3 4),tP 1 (m4 0 3 1 4 2 7 3 3),tP 1 (m4 0 3 1 4 2 6 3 4),tP 1 (m4 0 3 1 4 2 6 3 2),tN 0 (m4 0 3 1 4 2 5 3 5),tN 0 (m4 0 3 1 4 2 5 3 3),tN 0 (m4 0 3 1 4 2 4 3 6),tP 1 (m4 0 3 1 4 2 3 3 5),tN 1 (m4 0 3 1 3 2 6 3 3),tN 0 (m4 0 3 1 3 2 5 3 4),tP 1 (m4 0 3 1 3 2 4 3 3),tP 1 (m4 0 3 1 3 2 3 3 4),tP 1 (m4 0 3 1 2 2 5 3 3),tN 0 (m4 0 3 1 2 2 3 3 3),tP 1 (m4 0 2 1 10 2 2 3 3),tN 0 (m4 0 2 1 9 2 1 3 3),tN 0 (m4 0 2 1 8 2 2 3 1),tN 0 (m4 0 2 1 7 2 7 3 5),tP 1 (m4 0 2 1 7 2 4 3 4),tP 1 (m4 0 2 1 7 2 3 3 1),tP 1 (m4 0 2 1 6 2 5 3 4),tP 1 (m4 0 2 1 6 2 4 3 5),tN 0 (m4 0 2 1 6 2 3 3 4),tP 1 (m4 0 2 1 6 2 2 3 5),tP 2 (m4 0 2 1 5 2 5 3 5),tP 1 (m4 0 2 1 5 2 5 3 3),tN 0 (m4 0 2 1 5 2 4 3 4),tN 1 (m4 0 2 1 5 2 3 3 5),tN 0 (m4 0 2 1 5 2 2 3 2),tN 0 (m4 0 2 1 5 2 1 3 5),tP 1 (m4 0 2 1 4 2 6 3 3),tN 0 (m4 0 2 1 4 2 5 3 2),tN 0 (m4 0 2 1 4 2 4 3 5),tN 1 (m4 0 2 1 4 2 4 3 3),tP 1 (m4 0 2 1 4 2 2 3 5),tN 0 (m4 0 2 1 3 2 7 3 3),tP 1 (m4 0 2 1 3 2 5 3 3),tP 1 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 1 1 7 2 5 3 4),tN 0 (m4 0 1 1 7 2 2 3 5),tN 0 (m4 0 1 1 6 2 5 3 5),tP 2 (m4 0 1 1 6 2 4 3 4),tP 1 (m4 0 1 1 6 2 3 3 5),tP 1 (m4 0 1 1 6 2 1 3 5),tP 1 (m4 0 1 1 5 2 5 3 2),tP 1 (m4 0 1 1 5 2 4 3 5),tN 0 (m4 0 1 1 5 2 3 3 4),tN 0 (m4 0 1 1 5 2 2 3 5),tN 0 (m3 0 1 1 5 3 1),tN 0 (m4 0 1 1 4 2 6 3 2),tP 1 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 4 3 3),tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 0 1 2 5 3 3),tP 1 (m3 0 1 2 3 3 3),tN 0 (m3 1 7 2 4 3 4),tP 1 (m3 1 6 2 3 3 4),tP 1 (m3 1 5 2 2 3 2),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tN 0 (m3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .divGuard 8080 8079 1,
  .divGuard 8081 8080 2,
  .divGuard 8082 8081 4,
  .divGuard 8083 8082 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 8084 [(7756,[tP 1 m0]),(7822,[tN 0 (m4 0 6 1 3 2 7 3 3),tP 1 (m4 0 6 1 2 2 6 3 3),tP 1 (m4 0 5 1 6 2 9 3 5),tN 0 (m4 0 5 1 5 2 8 3 5),tN 0 (m4 0 5 1 4 2 7 3 3),tN 0 (m4 0 5 1 3 2 8 3 3),tP 1 (m4 0 5 1 3 2 6 3 3),tP 1 (m4 0 5 1 2 2 7 3 3),tP 2 (m4 0 4 1 8 2 5 3 2),tN 4 (m4 0 4 1 7 2 6 3 2),tP 1 (m4 0 4 1 7 2 5 3 3),tN 1 (m4 0 4 1 7 2 4 3 2),tP 1 (m4 0 4 1 6 2 8 3 5),tP 4 (m4 0 4 1 6 2 7 3 2),tP 5 (m4 0 4 1 6 2 5 3 2),tN 0 (m4 0 4 1 6 2 4 3 3),tN 0 (m4 0 4 1 5 2 8 3 2),tN 0 (m4 0 4 1 5 2 7 3 5),tN 0 (m4 0 4 1 5 2 6 3 4),tN 3 (m4 0 4 1 5 2 6 3 2),tP 1 (m4 0 4 1 4 2 7 3 2),tN 0 (m4 0 4 1 4 2 6 3 3),tP 1 (m4 0 4 1 4 2 5 3 4),tP 1 (m4 0 4 1 3 2 6 3 2),tP 1 (m4 0 4 1 3 2 5 3 3),tN 0 (m4 0 4 1 2 2 5 3 2),tN 1 (m4 0 3 1 11 2 7 3 4),tP 5 (m4 0 3 1 10 2 8 3 4),tN 0 (m4 0 3 1 10 2 7 3 5),tP 2 (m4 0 3 1 10 2 6 3 4),tN 3 (m4 0 3 1 9 2 9 3 4),tN 4 (m4 0 3 1 9 2 7 3 4),tP 1 (m4 0 3 1 9 2 6 3 5),tP 2 (m4 0 3 1 9 2 5 3 2),tP 1 (m4 0 3 1 8 2 10 3 4),tP 4 (m4 0 3 1 8 2 8 3 4),tP 1 (m4 0 3 1 8 2 6 3 6),tN 2 (m4 0 3 1 8 2 6 3 2),tP 1 (m4 0 3 1 8 2 5 3 3),tN 1 (m4 0 3 1 8 2 4 3 2),tN 0 (m4 0 3 1 7 2 9 3 4),tN 0 (m4 0 3 1 7 2 7 3 2),tP 1 (m4 0 3 1 7 2 6 3 3),tN 0 (m4 0 3 1 7 2 5 3 6),tP 3 (m4 0 3 1 7 2 5 3 2),tN 0 (m4 0 3 1 7 2 4 3 3),tP 3 (m4 0 3 1 6 2 8 3 2),tN 0 (m4 0 3 1 6 2 7 3 3),tP 1 (m4 0 3 1 6 2 6 3 4),tP 1 (m4 0 3 1 6 2 6 3 2),tN 0 (m4 0 3 1 6 2 5 3 3),tN 0 (m4 0 3 1 6 2 4 3 4),tN 0 (m4 0 3 1 5 2 9 3 2),tN 2 (m4 0 3 1 5 2 7 3 2),tP 1 (m4 0 3 1 5 2 6 3 3),tN 1 (m4 0 3 1 5 2 5 3 4),tP 1 (m4 0 3 1 5 2 3 3 4),tP 1 (m4 0 3 1 4 2 8 3 2),tN 0 (m4 0 3 1 4 2 6 3 2),tP 1 (m4 0 3 1 4 2 4 3 4),tP 1 (m4 0 3 1 3 2 7 3 2),tP 2 (m4 0 2 1 10 2 7 3 6),tN 0 (m4 0 2 1 10 2 6 3 5),tP 2 (m4 0 2 1 10 2 4 3 3),tN 0 (m4 0 2 1 9 2 8 3 6),tN 1 (m4 0 2 1 9 2 6 3 6),tP 1 (m4 0 2 1 9 2 5 3 5),tN 4 (m4 0 2 1 9 2 5 3 3),tP 1 (m4 0 2 1 9 2 4 3 4),tN 1 (m4 0 2 1 9 2 3 3 3),tP 1 (m4 0 2 1 8 2 7 3 6),tN 1 (m4 0 2 1 8 2 7 3 2),tP 3 (m4 0 2 1 8 2 6 3 3),tP 6 (m4 0 2 1 8 2 4 3 3),tN 1 (m4 0 2 1 8 2 4 3 1),tN 0 (m4 0 2 1 8 2 3 3 4),tP 1 (m4 0 2 1 8 2 3 3 2),tP 5 (m4 0 2 1 7 2 8 3 2),tN 2 (m4 0 2 1 7 2 7 3 3),tP 2 (m4 0 2 1 7 2 6 3 2),tN 1 (m4 0 2 1 7 2 5 3 3),tP 5 (m4 0 2 1 7 2 5 3 1),tN 0 (m4 0 2 1 7 2 4 3 2),tN 0 (m4 0 2 1 7 2 3 3 5),tN 0 (m4 0 2 1 7 2 3 3 3),tP 2 (m4 0 2 1 7 2 3 3 1),tN 0 (m4 0 2 1 7 2 2 3 2),tN 3 (m4 0 2 1 6 2 9 3 2),tN 4 (m4 0 2 1 6 2 7 3 2),tP 3 (m4 0 2 1 6 2 6 3 3),tN 3 (m4 0 2 1 6 2 6 3 1),tP 1 (m4 0 2 1 6 2 5 3 4),tN 0 (m4 0 2 1 6 2 4 3 3),tN 4 (m4 0 2 1 6 2 4 3 1),tP 1 (m4 0 2 1 6 2 2 3 5),tP 1 (m4 0 2 1 5 2 10 3 2),tP 4 (m4 0 2 1 5 2 8 3 2),tP 1 (m4 0 2 1 5 2 7 3 1),tP 4 (m4 0 2 1 5 2 5 3 1),tN 0 (m4 0 2 1 5 2 4 3 4),tP 1 (m4 0 2 1 5 2 4 3 2),tN 0 (m4 0 2 1 4 2 9 3 2),tN 0 (m4 0 2 1 4 2 6 3 1),tN 0 (m4 0 2 1 4 2 3 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 1 2 4 3 2),tP 1 (m3 0 2 2 5 3 2),tN 1 (m4 0 1 1 11 2 4 3 3),tP 5 (m4 0 1 1 10 2 5 3 3),tN 0 (m4 0 1 1 10 2 4 3 4),tP 2 (m4 0 1 1 10 2 3 3 3),tN 3 (m4 0 1 1 9 2 6 3 3),tN 1 (m4 0 1 1 9 2 4 3 5),tN 4 (m4 0 1 1 9 2 4 3 3),tP 2 (m4 0 1 1 9 2 4 3 1),tP 2 (m4 0 1 1 9 2 3 3 4),tP 1 (m4 0 1 1 8 2 7 3 3),tP 1 (m4 0 1 1 8 2 5 3 5),tP 4 (m4 0 1 1 8 2 5 3 3),tN 6 (m4 0 1 1 8 2 5 3 1),tP 1 (m4 0 1 1 8 2 4 3 2),tP 3 (m4 0 1 1 8 2 3 3 5),tN 0 (m4 0 1 1 8 2 2 3 4),tN 0 (m4 0 1 1 7 2 6 3 3),tP 9 (m4 0 1 1 7 2 6 3 1),tN 0 (m4 0 1 1 7 2 5 3 2),tN 0 (m4 0 1 1 7 2 4 3 5),tP 1 (m4 0 1 1 7 2 3 3 2),tN 0 (m4 0 1 1 7 2 2 3 5),tN 4 (m4 0 1 1 6 2 7 3 1),tN 1 (m4 0 1 1 6 2 4 3 2),tP 1 (m3 0 1 1 6 3 2),tP 1 (m4 0 1 1 5 2 8 3 1),tN 0 (m4 0 1 1 5 2 1 3 2),tP 1 (m4 0 1 1 4 2 4 3 2),tP 2 (m3 1 10 2 4 3 5),tN 0 (m3 1 10 2 3 3 4),tN 0 (m3 1 9 2 5 3 5),tN 1 (m3 1 9 2 3 3 5),tP 1 (m3 1 9 2 2 3 4),tN 0 (m3 1 9 2 2 3 2),tP 1 (m3 1 8 2 4 3 5),tN 0 (m3 1 8 2 3 3 2),tP 2 (m3 1 8 2 1 3 2),tP 1 (m3 1 7 2 2 3 2),tP 2 (m3 1 6 2 2 3 1),tN 0 (m3 1 6 2 1 3 2),tN 6 (m3 1 5 2 3 3 1),tP 1 (m3 1 5 2 2 3 2),tP 9 (m3 1 4 2 4 3 1),tN 0 (m3 1 4 2 3 3 2),tP 1 (m3 1 4 2 1 3 2),tN 4 (m3 1 3 2 5 3 1),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 6 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .divGuard 8085 8084 1,
  .divGuard 8086 8085 2,
  .divGuard 8087 8086 4,
  .divGuard 8088 8087 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 8089 [(7801,[tP 1 m0]),(7822,[tN 0 (m4 0 4 1 5 2 4 3 2),tN 0 (m4 0 4 1 5 2 3 3 3),tP 2 (m4 0 4 1 4 2 5 3 2),tP 2 (m4 0 4 1 4 2 4 3 3),tP 1 (m4 0 4 1 4 2 3 3 2),tP 1 (m4 0 4 1 4 2 2 3 3),tN 0 (m4 0 4 1 3 2 6 3 2),tN 0 (m4 0 4 1 3 2 5 3 3),tN 1 (m4 0 4 1 3 2 4 3 2),tN 1 (m4 0 4 1 3 2 3 3 3),tP 1 (m4 0 4 1 2 2 5 3 2),tP 1 (m4 0 4 1 2 2 4 3 3),tP 1 (m4 0 3 1 8 2 6 3 4),tP 1 (m4 0 3 1 8 2 5 3 5),tN 1 (m4 0 3 1 7 2 7 3 4),tN 1 (m4 0 3 1 7 2 6 3 5),tN 0 (m4 0 3 1 7 2 5 3 4),tN 0 (m4 0 3 1 7 2 4 3 5),tP 1 (m4 0 3 1 6 2 8 3 4),tP 1 (m4 0 3 1 6 2 7 3 5),tP 2 (m4 0 3 1 6 2 6 3 4),tP 2 (m4 0 3 1 6 2 5 3 5),tN 0 (m4 0 3 1 6 2 4 3 2),tN 0 (m4 0 3 1 6 2 3 3 3),tN 0 (m4 0 3 1 5 2 7 3 4),tN 0 (m4 0 3 1 5 2 6 3 5),tP 1 (m4 0 3 1 5 2 5 3 2),tP 1 (m4 0 3 1 5 2 4 3 3),tP 1 (m4 0 3 1 5 2 3 3 2),tP 1 (m4 0 3 1 5 2 2 3 3),tP 1 (m4 0 3 1 4 2 6 3 2),tP 1 (m4 0 3 1 4 2 5 3 3),tN 0 (m4 0 3 1 4 2 4 3 2),tN 0 (m4 0 3 1 4 2 3 3 3),tN 0 (m4 0 3 1 3 2 7 3 2),tN 0 (m4 0 3 1 3 2 6 3 3),tN 0 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 3 1 3 2 4 3 3),tP 1 (m4 0 3 1 2 2 6 3 2),tP 1 (m4 0 3 1 2 2 5 3 3),tN 0 (m4 0 2 1 7 2 6 3 6),tN 0 (m4 0 2 1 7 2 5 3 7),tN 0 (m4 0 2 1 7 2 3 3 3),tN 0 (m4 0 2 1 7 2 2 3 4),tP 1 (m4 0 2 1 6 2 5 3 6),tP 1 (m4 0 2 1 6 2 4 3 7),tP 2 (m4 0 2 1 6 2 4 3 3),tP 2 (m4 0 2 1 6 2 3 3 4),tP 1 (m4 0 2 1 6 2 2 3 3),tP 1 (m4 0 2 1 6 2 1 3 4),tP 1 (m4 0 2 1 5 2 6 3 2),tN 0 (m4 0 2 1 5 2 4 3 4),tN 1 (m4 0 2 1 5 2 3 3 3),tP 1 (m4 0 2 1 5 2 3 3 1),tN 1 (m4 0 2 1 5 2 2 3 4),tP 1 (m4 0 2 1 5 2 2 3 2),tN 1 (m4 0 2 1 4 2 7 3 2),tN 1 (m4 0 2 1 4 2 6 3 3),tN 0 (m4 0 2 1 4 2 5 3 2),tN 1 (m4 0 2 1 4 2 4 3 1),tP 1 (m4 0 2 1 4 2 3 3 4),tN 1 (m4 0 2 1 4 2 3 3 2),tN 0 (m4 0 2 1 4 2 2 3 1),tN 0 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 8 3 2),tP 1 (m4 0 2 1 3 2 7 3 3),tP 2 (m4 0 2 1 3 2 6 3 2),tP 2 (m4 0 2 1 3 2 5 3 3),tP 1 (m4 0 2 1 3 2 5 3 1),tP 1 (m4 0 2 1 3 2 4 3 2),tP 2 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 2 2 7 3 2),tN 0 (m4 0 2 1 2 2 6 3 3),tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 1 1 8 2 3 3 3),tP 1 (m4 0 1 1 8 2 2 3 4),tN 1 (m4 0 1 1 7 2 4 3 3),tN 1 (m4 0 1 1 7 2 3 3 4),tN 0 (m4 0 1 1 7 2 2 3 3),tN 0 (m4 0 1 1 7 2 1 3 4),tP 1 (m4 0 1 1 6 2 5 3 3),tP 1 (m4 0 1 1 6 2 4 3 4),tP 1 (m4 0 1 1 6 2 3 3 5),tP 2 (m4 0 1 1 6 2 3 3 3),tN 0 (m4 0 1 1 6 2 3 3 1),tP 1 (m4 0 1 1 6 2 2 3 6),tP 2 (m4 0 1 1 6 2 2 3 4),tN 0 (m4 0 1 1 6 2 2 3 2),tN 0 (m4 0 1 1 5 2 4 3 3),tP 3 (m4 0 1 1 5 2 4 3 1),tN 0 (m4 0 1 1 5 2 3 3 4),tP 3 (m4 0 1 1 5 2 3 3 2),tN 0 (m4 0 1 1 5 2 2 3 5),tN 0 (m4 0 1 1 5 2 1 3 6),tN 2 (m4 0 1 1 4 2 5 3 1),tN 2 (m4 0 1 1 4 2 4 3 2),tP 1 (m4 0 1 1 3 2 6 3 1),tP 1 (m4 0 1 1 3 2 5 3 2),tN 0 (m3 1 7 2 3 3 5),tN 0 (m3 1 7 2 2 3 6),tP 1 (m3 1 6 2 2 3 5),tP 1 (m3 1 6 2 1 3 6),tN 0 (m3 1 3 2 1 3 1),tN 0 (m2 1 3 3 2),tP 3 (m3 1 2 2 2 3 1),tP 3 (m3 1 2 2 1 3 2),tN 2 (m3 1 1 2 3 3 1),tN 2 (m3 1 1 2 2 3 2),tP 1 (m2 2 4 3 1),tP 1 (m2 2 3 3 2)])],
  .divGuard 8090 8089 1,
  .divGuard 8091 8090 2,
  .divGuard 8092 8091 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .divGuard 8093 8092 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

def stepChunk28 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37

theorem step28_ok : checkStepChunk bank (deg3Guards 1) stepChunk28 = true := by
  unfold stepChunk28 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
