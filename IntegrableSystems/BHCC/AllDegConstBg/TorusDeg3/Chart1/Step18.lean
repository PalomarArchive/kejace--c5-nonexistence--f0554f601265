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
  .comb 7405 [(7397,[tP 1 m0]),(7382,[tP 1 (m2 1 3 2 1),tN 0 (m2 1 2 2 2),tN 0 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 7406 [(7396,[tP 1 m0]),(7382,[tP 1 (m2 1 3 2 2),tN 0 (m2 1 1 2 2)])],
  .comb 7407 [(7371,[tP 1 m0]),(7382,[tP 1 (m3 1 3 2 2 3 1),tP 1 (m3 1 2 2 3 3 1),tN 0 (m3 1 1 2 2 3 1),tN 0 (m2 2 3 3 1)])],
  .comb 7408 [(7379,[tP 1 m0]),(7382,[tP 1 (m3 0 1 1 2 2 1),tN 0 (m2 0 1 2 1),tN 0 (m2 1 4 2 2),tN 0 (m2 1 3 2 3),tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7409 [(7380,[tP 1 m0]),(7382,[tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 7410 [(7383,[tP 1 m0]),(7382,[tP 1 (m2 1 2 2 1),tN 0 (m1 2 1)])],
  .comb 7411 [(7311,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m1 0 1),tN 0 (m1 1 1)])],
  .comb 7412 [(7312,[tN 0 (m2 1 1 2 1)]),(7322,[tN 0 (m4 0 3 1 3 2 2 3 3),tN 0 (m4 0 2 1 4 2 1 3 4),tP 2 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 5 2 1 3 4),tN 0 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m2 2 2 3 1),tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7413 [(7402,[tN 0 m0]),(7322,[tP 1 (m2 1 4 3 1),tP 2 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 7414 [(7313,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 7415 [(7314,[tN 0 m0]),(7322,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m3 1 4 2 1 3 3)])],
  .comb 7416 [(7315,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 1 4 2 1 3 3),tN 0 (m3 1 3 2 2 3 3),tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 7417 [(7316,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 2 1 1 3 2)])],
  .comb 7418 [(7317,[tN 0 (m2 1 1 2 1)]),(7322,[tN 0 (m4 0 2 1 3 2 2 3 1),tP 1 (m2 0 1 3 1)])],
  .comb 7419 [(7318,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 1 3 3),tN 0 (m2 1 2 3 3),tP 1 (m2 1 2 3 1)])],
  .comb 7420 [(7319,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 1 1 3 3 3),tP 1 (m2 1 4 3 3),tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 7421 [(7320,[tN 0 (m2 1 3 2 2),tP 1 (m2 1 1 2 2)]),(7322,[tN 0 (m3 0 2 1 3 2 3),tP 1 (m2 0 1 2 1),tP 1 (m1 1 2),tN 0 (m1 2 2)])],
  .comb 7422 [(7321,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 3 2 1 3 4),tN 0 (m3 0 2 1 2 3 2),tP 1 (m2 0 2 3 2),tN 1 (m4 0 1 1 4 2 1 3 4),tP 2 (m3 0 1 1 3 3 2),tN 1 (m3 0 1 1 1 3 2),tP 1 (m3 1 5 2 1 3 4),tN 0 (m2 1 4 3 2),tP 1 (m2 1 2 3 2)])],
  .comb 7423 [(7323,[tN 0 (m2 1 3 2 2),tP 1 (m2 1 1 2 2)]),(7322,[tN 0 (m3 0 2 1 2 2 2),tP 1 (m2 1 4 2 2),tN 0 (m2 1 2 2 2),tP 1 m0])],
  .comb 7424 [(7324,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m3 0 1 1 2 3 4),tN 0 (m3 1 3 2 1 3 3),tP 1 (m2 1 3 3 4),tP 1 (m3 1 1 2 1 3 1),tN 0 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 7425 [(7325,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 7426 [(7326,[tN 0 (m3 0 1 1 4 2 1),tP 1 (m3 0 1 1 2 2 1)]),(7322,[tN 0 (m3 0 1 1 4 2 2),tP 1 (m3 0 1 1 3 2 3),tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 7427 [(7327,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m2 1 2 3 2),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 7428 [(7328,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 3),tN 0 (m3 0 2 1 2 3 1),tP 1 (m2 0 2 3 1),tN 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 5 2 1 3 3),tP 1 (m2 1 4 3 1),tP 1 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 7429 [(7329,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 2 (m3 0 3 1 1 3 1),tN 0 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m2 0 2 3 1),tN 1 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m2 1 4 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 7430 [(7330,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 2 1 3 3 3),tN 0 (m3 0 1 1 4 3 3),tN 0 (m4 0 1 1 2 2 2 3 3),tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 3 2 2 3 3)])],
  .comb 7431 [(7331,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 2 1 1 3 4),tP 1 (m3 0 1 1 2 3 4),tN 0 (m2 1 3 3 4),tP 1 (m2 1 1 3 2)])],
  .comb 7432 [(7332,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 1 1 2 3 3),tP 1 (m2 1 3 3 3),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 7433 [(7333,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m2 1 1 3 2)])],
  .comb 7434 [(7334,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 2 1 1 3 4),tN 0 (m2 1 1 3 2)])],
  .comb 7435 [(7335,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 2 1 1 3 4),tN 0 (m3 0 1 1 2 3 4)])],
  .comb 7436 [(7336,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m2 0 2 3 2),tN 0 (m3 0 1 1 3 3 4),tN 0 (m3 0 1 1 1 3 2),tP 1 (m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 7437 [(7337,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 3 1 1 3 3),tP 2 (m3 0 2 1 2 3 3),tN 0 (m3 0 1 1 3 3 3),tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 7438 [(7338,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 7439 [(7339,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 3 2 2 3 3),tP 1 (m4 0 2 1 4 2 2 3 3),tN 0 (m4 0 2 1 4 2 1 3 4),tP 1 (m3 0 2 1 3 3 2),tN 0 (m3 0 2 1 1 3 2),tP 2 (m4 0 1 1 5 2 1 3 4),tN 1 (m3 0 1 1 4 3 2),tN 1 (m4 0 1 1 3 2 1 3 2),tP 2 (m4 0 1 1 2 2 2 3 2),tP 2 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 1 6 2 1 3 4),tP 1 (m2 1 5 3 2),tP 2 (m3 1 4 2 1 3 2),tN 1 (m3 1 3 2 2 3 2),tN 0 (m2 1 3 3 2),tN 0 (m3 1 2 2 1 3 2)])],
  .comb 7440 [(7340,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 1 2 1 3 3),tP 1 (m3 0 1 1 2 3 4),tN 0 (m2 1 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 7441 [(7341,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 3 3 4),tN 0 (m3 0 1 1 3 3 2),tN 0 (m2 1 4 3 4),tP 1 (m2 1 4 3 2)])],
  .comb 7442 [(7342,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 1 1 5 2 1 3 3),tP 1 (m3 0 1 1 4 3 3),tP 1 (m3 0 1 1 4 3 1),tN 1 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1),tP 1 (m3 1 6 2 1 3 3),tN 0 (m2 1 5 3 3),tN 0 (m2 1 5 3 1),tP 2 (m2 1 3 3 1),tN 0 (m2 1 1 3 1)])],
  .comb 7443 [(7343,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 3 2 1 3 2),tP 2 (m3 0 2 1 2 3 1),tN 0 (m2 0 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m3 0 1 1 3 3 1),tP 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 7444 [(7344,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m3 0 1 1 3 3 4),tN 0 (m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 7445 [(7345,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 1 2 3 3),tN 0 (m2 1 3 3 3)])],
  .comb 7446 [(7346,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 2 1 3 3 3),tP 1 (m3 0 1 1 4 3 3),tP 1 (m3 0 1 1 2 3 3),tN 0 (m2 1 3 3 3)])],
  .comb 7447 [(7347,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 2 3 4),tN 0 (m2 1 3 3 4),tP 1 (m2 1 1 3 2)])],
  .comb 7448 [(7348,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 2),tP 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tN 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 4 3 1),tP 1 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 7449 [(7349,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 3 1 1 3 2),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 7450 [(7350,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 3 1 1 3 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7451 [(7351,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 1 3 4),tN 0 (m3 0 1 1 1 3 2),tN 0 (m2 1 2 3 4),tP 1 (m2 1 2 3 2)])],
  .comb 7452 [(7352,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 1 1 1 3 4),tP 1 (m2 1 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 7453 [(7353,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 3 2 1 3 2),tP 1 (m3 0 2 1 2 3 1),tN 0 (m2 0 2 3 1),tP 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 7454 [(7356,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 1 (m1 0 1),tP 1 (m1 1 1)])],
  .comb 7455 [(7358,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m2 0 2 3 2),tP 1 (m3 0 1 1 3 3 2),tP 1 (m3 0 1 1 1 3 2),tN 0 (m2 1 4 3 2)])],
  .comb 7456 [(7357,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 3 1 1 3 2),tP 1 (m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 7457 [(7359,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 2 1 3 3 4),tP 1 (m3 0 1 1 4 3 4),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 1 3 2 2 3 2)])],
  .comb 7458 [(7365,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 3),tN 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 0 1 3 1),tN 0 (m2 1 3 3 1)])],
  .comb 7459 [(7360,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m3 0 2 1 2 3 1),tN 1 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 1 3 1),tP 1 (m2 1 4 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 7460 [(7361,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 1 3 3),tN 0 (m3 0 3 1 2 3 4),tP 1 (m3 0 2 1 3 3 4),tN 0 (m3 0 1 1 4 3 4),tP 1 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 7461 [(7362,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 2 1 3 3 3),tP 1 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 7462 [(7363,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 1 3 4),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 7463 [(7364,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 7464 [(7366,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 2 1 3 3 3),tN 0 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 2 3 3),tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 7465 [(7367,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 2 3 2),tN 1 (m3 0 3 1 1 3 1),tN 0 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tP 2 (m2 0 2 3 1),tP 2 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 7466 [(7368,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 1 3 2),tN 0 (m2 1 2 3 2)])],
  .comb 7467 [(7369,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 2 2 2 3 2),tP 1 (m3 0 2 1 2 3 1),tN 0 (m2 0 2 3 1),tP 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 4 3 1)])],
  .comb 7468 [(7370,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 2 1 3 2 1 3 4),tN 0 (m3 0 2 1 2 3 2),tP 1 (m2 0 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 4),tP 1 (m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 7469 [(7407,[tN 0 m0]),(7322,[tN 0 (m3 0 1 1 2 3 4),tP 1 (m3 1 4 2 1 3 2),tP 2 (m3 1 3 2 2 3 2),tP 1 (m2 1 3 3 4),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 7470 [(7372,[tN 0 (m2 1 1 2 1)]),(7322,[tN 0 (m4 0 3 1 3 2 3 3 3),tP 1 (m4 0 2 1 5 2 3 3 2),tP 1 (m4 0 2 1 5 2 2 3 1),tN 0 (m4 0 2 1 4 2 2 3 4),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 1 1 6 2 2 3 3),tP 1 (m4 0 1 1 5 2 2 3 4),tN 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 1 7 2 2 3 3),tN 0 (m3 1 6 2 1 3 1),tN 0 (m3 1 5 2 2 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 7471 [(7373,[tN 0 (m3 0 1 1 1 2 1)]),(7322,[tP 1 (m4 0 3 1 3 2 2 3 3),tP 1 (m4 0 2 1 4 2 1 3 4),tP 1 (m4 0 2 1 3 2 2 3 4),tP 1 (m4 0 2 1 3 2 1 3 5),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 5 2 1 3 4),tN 0 (m4 0 1 1 4 2 2 3 4),tN 0 (m4 0 1 1 4 2 1 3 5),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 0 1 2 3 3 1),tN 0 (m3 0 1 2 2 3 2),tP 1 (m1 3 1)])],
  .comb 7472 [(7374,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 1 1 3 2 1 3 4),tN 0 (m3 0 1 1 3 3 5),tP 1 (m3 1 4 2 1 3 4),tP 1 (m2 1 4 3 5),tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 7473 [(7375,[tN 0 (m1 2 1)]),(7322,[tP 1 (m4 0 2 1 4 2 2 3 1),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 0 1 3 2)])],
  .comb 7474 [(7299,[tN 0 (m2 1 1 2 1)]),(7322,[tP 1 (m1 3 1)])],
  .comb 7475 [(7376,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 4 1 3 2 4 3 2),tP 1 (m4 0 3 1 4 2 3 3 3),tN 0 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 1 2 3 3 2),tP 1 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 5 2 3 3 3),tP 1 (m4 0 2 1 4 2 2 3 1),tP 1 (m3 0 2 1 4 3 3),tN 0 (m3 0 1 1 5 3 3)])],
  .comb 7476 [(7377,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m3 0 1 1 1 3 2),tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 7477 [(7378,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 4 1 1 2 1 3 3),tN 0 (m4 0 3 1 2 2 1 3 3),tN 0 (m3 0 2 1 3 3 4),tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 4 3 4),tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m2 1 3 3 2)])],
  .comb 7478 [(7409,[tN 0 (m2 1 4 2 1),tP 1 (m2 1 2 2 1)]),(7322,[tP 1 (m4 0 4 1 5 2 3 3 2),tP 1 (m4 0 3 1 6 2 2 3 3),tN 0 (m4 0 3 1 5 2 1 3 1),tP 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m4 0 2 1 7 2 2 3 3),tP 1 (m4 0 2 1 6 2 1 3 1),tN 0 (m4 0 2 1 5 2 2 3 1),tN 0 (m4 0 2 1 4 2 3 3 1),tN 0 (m4 0 2 1 4 2 1 3 1),tP 1 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 6 2 2 3 1),tN 1 (m4 0 1 1 5 2 3 3 1),tN 0 (m4 0 1 1 4 2 4 3 1),tN 0 (m2 0 1 3 1)])],
  .comb 7479 [(7408,[tN 0 (m2 1 1 2 1)]),(7322,[tP 1 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 2 1 4 2 2 3 3),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m2 0 2 3 1),tN 0 (m4 0 1 1 5 2 2 3 3),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m3 1 6 2 2 3 1),tN 1 (m3 1 5 2 3 3 1),tN 0 (m3 1 5 2 1 3 3),tP 1 (m3 1 5 2 1 3 1),tN 0 (m3 1 4 2 4 3 1)])],
  .comb 7480 [(7410,[tN 0 (m2 1 1 2 2)]),(7322,[tP 1 (m4 0 4 1 3 2 3 3 1),tP 1 (m4 0 3 1 4 2 3 3 1),tP 1 (m4 0 3 1 3 2 4 3 1),tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 3 3 1),tP 1 (m3 1 4 2 2 3 1),tP 1 (m3 1 3 2 3 3 1),tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 7481 [(7384,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 7482 [(7385,[tN 0 (m2 1 2 2 1)]),(7322,[tN 0 (m4 0 4 1 3 2 2 3 2),tN 0 (m4 0 3 1 4 2 2 3 2),tN 0 (m4 0 3 1 3 2 3 3 2),tN 0 (m4 0 2 1 5 2 1 3 3),tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 1 1 6 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m1 3 1)])],
  .comb 7483 [(7386,[tN 0 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 1 2 1)]),(7322,[tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m1 3 1)])],
  .comb 7484 [(7387,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m3 0 2 1 3 3 3),tP 2 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 2 1 1 2 2 3 3),tP 2 (m3 0 1 1 4 3 3),tN 3 (m4 0 1 1 3 2 1 3 3),tP 2 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1),tN 0 (m2 1 5 3 3),tP 2 (m3 1 4 2 1 3 3),tN 0 (m3 1 3 2 2 3 3),tP 1 (m2 1 3 3 1),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 7485 [(7403,[tN 0 (m2 1 3 2 2),tP 1 (m2 1 1 2 2)]),(7322,[tN 0 (m4 0 3 1 4 2 3 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m3 1 5 2 3 3 1),tN 0 (m3 1 4 2 4 3 1),tN 0 (m1 3 1)])],
  .comb 7486 [(7404,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 1 1 5 3 1),tN 0 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 7487 [(7388,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 2 1 2 3 3),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m3 0 1 1 3 3 3),tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m3 1 3 2 1 3 3)])],
  .comb 7488 [(7390,[tN 0 m0]),(7322,[tN 0 (m4 0 1 1 4 2 1 3 4),tP 1 (m3 1 5 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 7489 [(7236,[tN 0 (m1 1 4),tP 1 (m1 1 2)]),(7322,[tP 1 (m1 3 1)])],
  .comb 7490 [(7392,[tN 0 (m1 1 1)]),(7322,[tP 1 (m4 0 3 1 3 2 2 3 3),tP 1 (m4 0 2 1 4 2 1 3 4),tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 5 2 1 3 4),tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 1 3 3 5),tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 1 4 2 1 3 4),tN 0 (m2 1 4 3 5),tP 1 (m2 2 2 3 1),tN 0 (m2 2 1 3 2),tP 1 (m1 3 1)])],
  .comb 7491 [(7391,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tP 1 (m4 0 1 1 3 2 2 3 3),tP 1 (m3 0 1 1 3 3 5),tN 0 (m4 0 1 1 2 2 3 3 3),tN 0 (m3 1 4 2 2 3 3),tN 0 (m2 1 4 3 5),tP 1 (m3 1 3 2 3 3 3),tP 1 (m2 1 2 3 3),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 7492 [(7393,[tN 0 (m1 1 2),tP 1 m0]),(7322,[tN 0 (m3 0 3 1 2 3 4),tP 1 (m3 0 2 1 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 7493 [(7395,[tN 0 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 1 2 1)]),(7322,[tP 1 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m1 3 2)])],
  .comb 7494 [(7406,[tN 0 (m1 0 1)]),(7322,[tP 1 (m4 0 2 1 4 2 1 3 4),tN 0 (m4 0 1 1 5 2 1 3 4),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m1 3 1)])],
  .comb 7495 [(7405,[tN 0 (m2 0 1 2 1)]),(7322,[tP 1 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 2 1 4 2 2 3 3),tN 0 (m2 0 2 3 1),tN 0 (m4 0 1 1 5 2 2 3 3),tN 0 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m1 3 1)])],
  .comb 7496 [(7400,[tN 0 (m2 1 1 2 2)]),(7322,[tP 1 (m4 0 3 1 4 2 3 3 2),tP 1 (m4 0 2 1 5 2 2 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tP 2 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 6 2 2 3 3),tN 0 (m4 0 1 1 5 2 3 3 1),tN 1 (m4 0 1 1 4 2 4 3 1),tN 0 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 3 2 5 3 1),tP 1 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 7497 [(7401,[tN 0 (m3 0 1 1 1 2 1)]),(7322,[tN 0 (m4 0 5 1 4 2 4 3 2),tN 0 (m4 0 5 1 3 2 5 3 2),tP 1 (m4 0 5 1 3 2 2 3 5),tP 1 (m4 0 4 1 5 2 4 3 2),tN 0 (m4 0 4 1 5 2 3 3 3),tP 1 (m4 0 4 1 4 2 5 3 2),tN 1 (m4 0 4 1 4 2 2 3 5),tP 1 (m4 0 4 1 4 2 1 3 6),tN 0 (m4 0 4 1 2 2 5 3 4),tN 0 (m4 0 4 1 2 2 2 3 3),tP 2 (m4 0 3 1 6 2 3 3 3),tP 1 (m4 0 3 1 5 2 2 3 5),tN 2 (m4 0 3 1 5 2 1 3 6),tP 2 (m4 0 3 1 4 2 3 3 3),tP 1 (m4 0 3 1 3 2 5 3 4),tP 1 (m4 0 3 1 3 2 4 3 1),tN 1 (m4 0 3 1 3 2 3 3 4),tP 3 (m4 0 3 1 3 2 2 3 3),tN 0 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 2 1 7 2 3 3 3),tN 0 (m4 0 2 1 6 2 2 3 3),tP 3 (m4 0 2 1 6 2 1 3 6),tN 3 (m4 0 2 1 5 2 3 3 3),tP 1 (m4 0 2 1 4 2 4 3 3),tN 0 (m4 0 2 1 4 2 4 3 1),tP 4 (m4 0 2 1 4 2 3 3 4),tN 2 (m4 0 2 1 4 2 2 3 3),tP 2 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 2 1 3 2 2 3 4),tP 2 (m4 0 2 1 2 2 2 3 3),tP 1 (m3 0 2 2 2 3 1),tP 1 (m2 0 2 3 3),tP 1 (m4 0 1 1 7 2 2 3 3),tN 0 (m4 0 1 1 7 2 1 3 6),tP 2 (m4 0 1 1 6 2 3 3 3),tN 0 (m4 0 1 1 5 2 4 3 3),tN 1 (m4 0 1 1 5 2 3 3 4),tP 1 (m4 0 1 1 5 2 2 3 3),tN 1 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 4 2 2 3 4),tN 0 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 1 2 2 3 1),tN 1 (m3 0 1 1 1 3 3),tP 1 (m3 0 1 2 1 3 3),tP 1 (m2 1 2 3 3),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 7498 [(7001,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1)]),(7414,[tN 0 (m1 2 2),tP 2 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 7499 [(7006,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1)]),(7414,[tP 2 (m1 2 2),tN 0 (m2 2 1 3 1),tN 0 m0])],
  .comb 7500 [(7010,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1)]),(7414,[tN 0 (m2 2 1 3 1),tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 7501 [(7014,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1)]),(7414,[tN 0 (m1 2 1),tP 1 (m1 3 1)])],
  .comb 7502 [(7412,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 4 2 2 3 3),tN 1 (m3 1 4 2 3 3 1),tP 1 (m3 1 3 2 4 3 1)])],
  .comb 7503 [(7413,[tN 0 m0]),(7414,[tP 1 m0])],
  .comb 7504 [(7415,[tN 0 m0]),(7414,[tP 1 (m3 1 3 2 2 3 2),tN 0 (m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 7505 [(7416,[tN 0 m0]),(7414,[tP 1 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tN 0 (m1 2 3)])],
  .comb 7506 [(7417,[tN 0 m0]),(7414,[tP 1 (m1 2 2)])],
  .comb 7507 [(7418,[tN 0 m0]),(7414,[tP 1 (m2 1 1 2 2)])],
  .comb 7508 [(7419,[tN 0 m0]),(7414,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 7509 [(7420,[tN 0 m0]),(7414,[tN 0 (m3 1 3 2 1 3 2)])],
  .comb 7510 [(7422,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m3 1 4 2 2 3 3)])],
  .comb 7511 [(7270,[tN 0 (m2 0 1 3 1)]),(7414,[tN 0 (m2 2 3 3 2),tP 1 (m1 2 3),tP 2 (m2 2 2 3 3),tN 1 (m2 2 2 3 1),tN 0 (m2 2 1 3 4),tP 1 (m2 2 1 3 2)])],
  .comb 7512 [(7424,[tN 0 m0]),(7414,[tP 1 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3),tN 0 (m1 2 2),tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 7513 [(7425,[tN 0 m0]),(7414,[tP 1 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 7514 [(7293,[tN 0 m0]),(7414,[tP 2 (m2 1 2 2 2),tN 1 (m3 1 2 2 1 3 1),tN 1 (m1 2 2),tP 2 (m2 2 1 3 1)])],
  .comb 7515 [(7427,[tN 0 (m2 0 1 3 1)]),(7414,[tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 2 2 3 2),tP 2 (m3 1 1 2 2 3 2),tN 1 (m2 1 1 2 2),tN 1 (m2 2 3 3 2),tP 2 (m1 2 3)])],
  .comb 7516 [(7428,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m3 0 1 1 1 2 2),tN 0 (m3 1 4 2 2 3 2),tN 0 (m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 7517 [(7429,[tN 0 m0]),(7414,[tP 1 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 7518 [(7432,[tN 0 m0]),(7414,[tN 0 (m3 1 2 2 1 3 2),tP 1 (m1 2 1),tN 0 (m1 3 1)])],
  .comb 7519 [(7430,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m2 0 1 2 2),tN 0 (m3 1 2 2 3 3 2),tP 1 (m1 2 3)])],
  .comb 7520 [(7433,[tN 0 m0]),(7414,[tN 0 (m2 2 1 3 1),tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 7521 [(7431,[tN 0 m0]),(7414,[tP 1 (m3 1 2 2 1 3 3),tP 1 (m1 2 2),tN 0 (m2 2 1 3 1)])],
  .comb 7522 [(7435,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 1 2 1 3 3),tN 0 (m2 2 1 3 1)])],
  .comb 7523 [(7436,[tN 0 m0]),(7414,[tP 1 (m3 0 1 2 1 3 1),tN 0 (m3 1 3 2 1 3 3)])],
  .comb 7524 [(7437,[tN 0 m0]),(7414,[tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 7525 [(7438,[tN 0 m0]),(7414,[tN 0 (m1 2 1)])],
  .comb 7526 [(7439,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 4 2 2 3 3),tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 1 5 2 2 3 3),tN 1 (m3 1 3 2 2 3 1),tP 2 (m3 1 2 2 3 3 1),tP 1 (m3 1 1 2 2 3 1),tN 1 (m2 2 3 3 1)])],
  .comb 7527 [(7441,[tN 0 (m1 3 1)]),(7414,[tP 1 (m3 1 3 2 1 3 4),tN 0 (m3 1 3 2 1 3 2),tN 0 (m2 2 2 3 2),tP 1 (m1 2 2)])],
  .comb 7528 [(7442,[tN 0 m0]),(7414,[tN 0 (m3 1 5 2 2 3 2),tP 1 (m3 1 4 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 7529 [(7444,[tN 0 m0]),(7414,[tP 1 (m3 1 3 2 1 3 3)])],
  .comb 7530 [(7447,[tN 0 m0]),(7414,[tP 1 (m3 1 2 2 1 3 3),tN 0 (m2 2 1 3 1),tP 1 m0])],
  .comb 7531 [(7445,[tN 0 m0]),(7414,[tP 1 (m3 1 2 2 1 3 2)])],
  .comb 7532 [(7450,[tN 0 m0]),(7414,[tP 1 (m2 0 1 2 2),tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 7533 [(7446,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 1 2 1),tP 1 (m3 1 2 2 1 3 2),tN 0 (m1 2 1)])],
  .comb 7534 [(7451,[tN 0 m0]),(7414,[tP 1 (m3 1 1 2 1 3 3),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 7535 [(7452,[tN 0 m0]),(7414,[tP 1 (m3 0 1 2 1 3 1),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 7536 [(7453,[tN 0 m0]),(7414,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 7537 [(7273,[tN 0 (m2 0 1 3 1)]),(7414,[tN 0 (m2 1 2 3 3),tP 1 (m2 1 2 3 1),tP 2 (m3 1 1 2 1 3 3),tN 1 (m3 1 1 2 1 3 1),tN 0 (m2 2 3 3 2),tP 1 (m1 2 3)])],
  .comb 7538 [(7456,[tN 0 m0]),(7414,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 7539 [(7455,[tN 0 m0]),(7414,[tN 0 (m3 0 1 2 1 3 1),tP 1 (m3 1 3 2 1 3 1)])],
  .comb 7540 [(7457,[tN 0 (m1 3 1)]),(7414,[tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 2 1),tP 2 (m3 1 1 2 2 3 2),tN 1 (m2 1 1 2 2),tN 0 (m2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 7541 [(7459,[tN 0 m0]),(7414,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 7542 [(7460,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 1 2 2 2),tN 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2),tP 2 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 7543 [(7461,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tN 0 (m2 1 2 3 1),tN 0 (m1 2 1)])],
  .comb 7544 [(7458,[tN 0 m0]),(7414,[tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 7545 [(7463,[tN 0 m0]),(7414,[tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 0 1 3 2)])],
  .comb 7546 [(7464,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m2 0 1 2 2),tN 0 (m3 1 2 2 1 3 2),tP 1 (m1 2 1)])],
  .comb 7547 [(7465,[tN 0 m0]),(7414,[tN 0 (m2 0 2 2 2),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 7548 [(7467,[tN 0 m0]),(7414,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 7549 [(7466,[tN 0 m0]),(7414,[tN 0 (m3 0 1 2 1 3 1),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 7550 [(7292,[tN 0 (m1 3 1)]),(7414,[tN 1 (m3 1 1 2 2 3 3),tP 1 (m2 2 4 3 2),tN 0 (m1 2 4),tN 0 (m2 2 3 3 3),tP 1 (m2 2 2 3 2)])],
  .comb 7551 [(7468,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 7552 [(7469,[tN 0 m0]),(7414,[tN 0 (m3 1 2 2 1 3 3),tP 1 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 7553 [(7470,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 4 2 3 3 3),tP 1 (m3 0 1 1 2 2 4),tP 1 (m3 1 6 2 3 3 2),tN 1 (m3 1 4 2 4 3 1),tP 1 (m2 1 4 2 3),tP 1 (m3 1 3 2 5 3 1),tP 1 (m2 1 3 2 4),tN 0 (m2 1 3 2 2)])],
  .comb 7554 [(7471,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 2 3 4),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 7555 [(7297,[tN 0 m0]),(7414,[tN 0 (m2 1 2 2 1)])],
  .comb 7556 [(7305,[tN 0 m0]),(7414,[tP 1 (m2 1 1 2 2),tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 7557 [(7295,[tN 0 m0]),(7414,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 7558 [(7472,[tN 0 m0]),(7414,[tN 0 (m3 1 3 2 2 3 3),tN 0 (m3 1 3 2 1 3 4)])],
  .comb 7559 [(7473,[tN 0 m0]),(7414,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m2 2 2 3 2)])],
  .comb 7560 [(7474,[tN 0 m0]),(7414,[tN 1 (m4 0 1 1 5 2 3 3 1),tP 1 (m4 0 1 1 4 2 4 3 1),tN 1 (m3 1 6 2 3 3 1),tP 1 (m3 1 5 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 7561 [(7475,[tN 0 m0]),(7414,[tP 1 (m4 0 2 1 4 2 4 3 2),tN 0 (m3 0 2 1 1 2 3),tP 1 (m4 0 1 1 4 2 1 3 2),tN 0 (m3 0 1 1 2 2 3)])],
  .comb 7562 [(7476,[tN 0 m0]),(7414,[tP 1 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1)])],
  .comb 7563 [(7477,[tN 0 (m1 3 1)]),(7414,[tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 1 2 2 1 3 2),tP 1 (m2 2 3 3 2),tN 0 (m1 2 3),tN 0 (m2 2 1 3 2)])],
  .comb 7564 [(7479,[tN 0 m0]),(7414,[tN 0 (m3 0 2 1 1 2 3),tP 1 (m4 0 1 1 4 2 3 3 2),tN 0 (m3 0 1 1 1 2 4),tP 1 (m3 1 4 2 2 3 2),tN 0 (m2 1 4 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 7565 [(7478,[tN 0 m0]),(7414,[tP 1 (m4 0 2 1 6 2 3 3 2)])],
  .comb 7566 [(7481,[tN 0 m0]),(7414,[tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 7567 [(7482,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 5 2 2 3 2),tN 0 (m2 1 2 2 2)])],
  .comb 7568 [(7484,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 3 2 1 3 2),tP 2 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 2),tP 1 (m3 0 1 1 1 2 3),tP 1 (m3 1 4 2 1 3 2),tN 1 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tN 0 (m2 1 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 7569 [(7487,[tN 0 m0]),(7414,[tN 0 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 1 2 2 2 3 2)])],
  .comb 7570 [(7488,[tN 0 m0]),(7414,[tN 0 (m3 1 4 2 2 3 3),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 7571 [(7490,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 4 2 2 3 3),tP 2 (m3 1 4 2 3 3 1),tN 0 (m3 1 3 2 4 3 1),tN 0 (m3 1 3 2 2 3 3),tP 1 (m3 1 3 2 1 3 4)])],
  .comb 7572 [(7491,[tN 0 m0]),(7414,[tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 1 3 4),tN 0 (m3 1 2 2 4 3 2),tN 0 (m3 1 1 2 3 3 2),tP 1 (m2 2 4 3 2),tP 1 (m2 2 2 3 2),tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 7573 [(7492,[tN 0 m0]),(7414,[tN 0 (m4 0 2 1 2 2 1 3 3)])],
  .comb 7574 [(7440,[tN 0 m0]),(7414,[tP 1 (m3 1 2 2 1 3 3)])],
  .comb 7575 [(7494,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 4 2 2 3 3),tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 7576 [(7495,[tN 0 m0]),(7414,[tP 1 (m4 0 1 1 4 2 3 3 2),tN 1 (m3 0 1 1 3 2 2),tP 3 (m3 0 1 1 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 7577 [(7496,[tN 0 m0]),(7414,[tN 1 (m3 0 2 1 2 2 3),tP 1 (m4 0 1 1 5 2 3 3 2),tP 1 (m4 0 1 1 3 2 3 3 2),tN 0 (m3 0 1 1 3 2 3)])],
  .comb 7578 [(7497,[tN 0 m0]),(7414,[tN 0 (m4 0 3 1 5 2 4 3 2),tP 1 (m4 0 3 1 4 2 2 3 5),tP 1 (m4 0 2 1 6 2 4 3 2),tN 1 (m4 0 2 1 5 2 2 3 5),tP 2 (m4 0 2 1 4 2 4 3 2),tP 4 (m4 0 2 1 4 2 3 3 3),tN 3 (m4 0 2 1 3 2 4 3 3),tN 0 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 3 3 3),tN 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 1 1 6 2 2 3 5),tN 1 (m4 0 1 1 5 2 4 3 2),tN 3 (m4 0 1 1 5 2 3 3 3),tP 4 (m4 0 1 1 4 2 4 3 3),tP 1 (m4 0 1 1 3 2 4 3 2),tP 1 (m4 0 1 1 3 2 3 3 3),tP 2 (m4 0 1 1 2 2 3 3 2)])],
  .comb 7579 [(7502,[tN 0 m0]),(7489,[tP 2 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 7580 [(7514,[tN 0 m0]),(7489,[tP 2 (m4 0 1 1 1 2 1 3 1),tN 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 7581 [(7554,[tN 0 m0]),(7489,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 7582 [(7225,[tN 0 (m2 1 4 2 2),tP 1 (m2 1 2 2 2)]),(7489,[tN 0 (m2 2 1 3 1),tP 1 m0])],
  .comb 7583 [(7550,[tN 0 m0]),(7489,[tP 2 (m3 0 1 1 1 3 4),tP 1 (m3 0 1 2 1 3 4),tN 0 (m2 0 1 3 5)])],
  .comb 7584 [(7553,[tN 0 m0]),(7489,[tP 2 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 7585 [(7557,[tN 0 m0]),(7489,[tN 1 (m3 0 1 1 1 3 2),tN 0 (m2 0 1 3 3)])],
  .comb 7586 [(7556,[tN 0 (m1 2 1)]),(7489,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 7587 [(7555,[tN 0 (m2 0 1 1 1)]),(7489,[tN 0 (m4 0 2 1 3 2 2 3 2),tN 2 (m4 0 2 1 2 2 3 3 2),tP 1 (m3 0 2 1 2 2 3),tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 2 1 2 2 1 3 4),tN 1 (m3 0 2 1 2 3 1),tN 1 (m4 0 2 1 1 2 4 3 2),tP 1 (m3 0 2 1 1 2 4),tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 4),tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 2 3 3 2),tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1)])],
  .comb 7588 [(7558,[tN 0 (m3 0 1 1 1 2 1)]),(7489,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 7589 [(7559,[tN 0 (m3 0 1 1 1 2 1)]),(7489,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m1 3 1)])],
  .comb 7590 [(7560,[tN 0 (m1 1 1)]),(7489,[tP 1 (m3 0 3 2 1 3 1),tP 2 (m4 0 2 1 6 2 1 3 2),tN 0 (m4 0 2 1 5 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 1),tP 2 (m4 0 1 1 7 2 1 3 2),tN 0 (m4 0 1 1 6 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 7591 [(7564,[tN 0 m0]),(7489,[tN 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 7592 [(7483,[tN 0 m0]),(7489,[tN 0 (m4 0 2 1 3 2 3 3 2),tN 2 (m4 0 2 1 2 2 4 3 2),tP 1 (m3 0 2 1 2 2 4),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 4),tN 1 (m4 0 2 1 1 2 5 3 2),tP 1 (m3 0 2 1 1 2 5),tP 1 (m4 0 2 1 1 2 4 3 1),tP 1 (m4 0 2 1 1 2 3 3 4),tP 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m3 0 2 2 4 3 2),tN 0 (m3 1 1 2 2 3 1),tN 0 (m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 7593 [(7570,[tN 0 m0]),(7489,[tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

def stepChunk18 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47

theorem step18_ok : checkStepChunk bank (deg3Guards 1) stepChunk18 = true := by
  unfold stepChunk18 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
