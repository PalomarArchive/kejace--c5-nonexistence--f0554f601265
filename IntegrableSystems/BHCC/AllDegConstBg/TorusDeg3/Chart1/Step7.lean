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
  .comb 3443 [(2596,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 2 3 3),tP 1 (m4 0 1 1 1 2 1 3 3)])],
  .comb 3444 [(2814,[tN 0 m0]),(694,[tP 2 (m3 0 2 1 3 3 1),tP 2 (m3 0 1 1 4 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3445 [(3007,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 2 2 3),tN 0 (m3 0 1 1 1 2 4)])],
  .comb 3446 [(3211,[tN 0 m0]),(694,[tP 2 (m3 0 2 1 3 2 1),tP 2 (m3 0 1 1 4 2 1),tP 1 (m3 0 1 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 3447 [(2816,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 3),tN 0 (m3 0 1 1 2 3 3)])],
  .comb 3448 [(3213,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 1 2 3),tP 1 (m3 0 1 1 2 2 3)])],
  .comb 3449 [(3214,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3450 [(3009,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 3451 [(2821,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3452 [(3217,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3453 [(2826,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3454 [(3221,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 3455 [(2830,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 2 3 2),tN 0 (m3 0 1 1 3 3 2)])],
  .comb 3456 [(3224,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3457 [(2831,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3458 [(2833,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 3459 [(3226,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3460 [(3227,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m3 0 1 1 3 2 2)])],
  .comb 3461 [(2611,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 3462 [(3019,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 3463 [(3020,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 3464 [(2612,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3465 [(3022,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3466 [(2836,[tN 0 m0]),(694,[tP 2 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 3467 [(2615,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 2 3 3)])],
  .comb 3468 [(2616,[tN 0 m0]),(694,[tP 2 (m4 0 4 1 1 2 1 3 2),tP 2 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 3469 [(3233,[tN 0 m0]),(694,[tP 2 (m4 0 2 1 3 2 2 3 1),tP 2 (m4 0 1 1 4 2 2 3 1),tP 1 (m4 0 1 1 3 2 3 3 1)])],
  .comb 3470 [(3026,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 3471 [(3027,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 2 3 1),tN 1 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 3 1 1 2 3 3 1)])],
  .comb 3472 [(2621,[tN 0 m0]),(694,[tP 2 (m4 0 3 1 1 2 1 3 2),tP 2 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 3473 [(2622,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 2 3 3)])],
  .comb 3474 [(3039,[tN 0 m0]),(694,[tN 1 (m4 0 3 1 1 2 2 3 1),tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 3475 [(3040,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 1 2 4 3 1)])],
  .comb 3476 [(2628,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 3477 [(2845,[tN 0 m0]),(694,[tP 2 (m3 0 2 1 3 3 2),tP 2 (m3 0 1 1 4 3 2),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3478 [(2629,[tN 0 m0]),(694,[tP 2 (m3 0 4 1 1 3 2),tP 2 (m3 0 3 1 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 3479 [(2846,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3480 [(2630,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 1 3 1),tN 1 (m4 0 3 1 2 2 1 3 1),tN 0 (m4 0 3 1 1 2 2 3 1)])],
  .comb 3481 [(2847,[tN 0 m0]),(694,[tP 2 (m4 0 2 1 2 2 1 3 1),tP 2 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3482 [(3248,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 3483 [(3044,[tN 0 m0]),(694,[tP 2 (m4 0 4 1 1 2 1 3 1),tP 2 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 3 1 1 2 2 3 1)])],
  .comb 3484 [(3045,[tN 0 m0]),(694,[tN 1 (m4 0 3 1 1 2 1 3 1),tN 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 3485 [(3046,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 2 2 3),tN 0 (m3 0 2 1 1 2 4)])],
  .comb 3486 [(3249,[tN 0 m0]),(694,[tP 2 (m3 0 2 1 3 2 2),tP 2 (m3 0 1 1 4 2 2),tP 1 (m3 0 1 1 3 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 3487 [(3047,[tN 0 m0]),(694,[tN 1 (m3 0 4 1 1 2 2),tN 1 (m3 0 3 1 2 2 2),tN 0 (m3 0 3 1 1 2 3)])],
  .comb 3488 [(2850,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3489 [(3251,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 1 1 3 2 3 3 1)])],
  .comb 3490 [(2857,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 3491 [(3256,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 1 1 2 2 3 3 1)])],
  .comb 3492 [(2861,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 0 (m3 1 2 2 1 3 3)])],
  .comb 3493 [(2641,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 0 (m3 0 1 2 2 3 3)])],
  .comb 3494 [(3261,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 3495 [(3057,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])],
  .comb 3496 [(3263,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 3497 [(3058,[tN 0 m0]),(694,[tP 1 (m3 0 3 2 2 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m3 0 2 2 3 3 2),tP 1 (m3 0 2 2 2 3 3)])],
  .comb 3498 [(3265,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 3499 [(3266,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3500 [(3060,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3501 [(3061,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3502 [(3267,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 3503 [(3268,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 2 3 2),tN 1 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 3 2 3 3 2),tN 0 (m4 0 1 1 3 2 2 3 3)])],
  .comb 3504 [(3062,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 4 3 2)])],
  .comb 3505 [(3063,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 2 3 2),tN 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 3 1 1 2 3 3 2),tN 0 (m4 0 3 1 1 2 2 3 3)])],
  .comb 3506 [(3067,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 3507 [(3272,[tN 0 m0]),(694,[tP 2 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 3)])],
  .comb 3508 [(3275,[tN 0 m0]),(694,[tP 2 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3509 [(3070,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3510 [(3071,[tN 0 m0]),(694,[tP 2 (m4 0 4 1 1 2 1 3 2),tP 2 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 3511 [(3072,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 4 3 1)])],
  .comb 3512 [(3276,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 2 3 1),tN 1 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3513 [(3073,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 2 3 1),tN 1 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 3 1 1 2 3 3 1),tN 0 (m4 0 3 1 1 2 2 3 2)])],
  .comb 3514 [(3277,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 3515 [(3278,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 3516 [(3074,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 3 3 3)])],
  .comb 3517 [(3280,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3518 [(3281,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 3519 [(3283,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 2 (m4 0 1 1 1 2 2 3 3),tP 1 (m4 0 1 1 1 2 1 3 4),tN 0 (m3 1 3 2 1 3 3),tN 1 (m3 1 2 2 2 3 3),tN 0 (m3 1 2 2 1 3 4)])],
  .comb 3520 [(3079,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3521 [(3080,[tN 0 m0]),(694,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3522 [(3286,[tN 0 m0]),(694,[tP 2 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 3523 [(3081,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3524 [(3287,[tN 0 m0]),(694,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 3525 [(3289,[tN 0 m0]),(694,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 3526 [(3290,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 3527 [(3291,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 3528 [(3083,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 0 1 2 3 3 3)])],
  .comb 3529 [(3084,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 2 3 3 2)])],
  .comb 3530 [(3085,[tN 0 m0]),(694,[tN 1 (m3 0 2 2 2 3 2),tN 0 (m3 0 2 2 1 3 3),tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 3531 [(3295,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2),tP 1 (m3 1 1 2 3 3 2),tP 1 (m3 1 1 2 2 3 3)])],
  .comb 3532 [(3296,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 2 3 2),tN 1 (m4 0 1 1 4 2 2 3 2),tN 1 (m4 0 1 1 3 2 3 3 2)])],
  .comb 3533 [(3089,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 2 3 2),tN 1 (m4 0 3 1 2 2 2 3 2),tN 1 (m4 0 3 1 1 2 3 3 2)])],
  .comb 3534 [(3091,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 1 2 4 3 3),tP 1 (m4 0 2 1 1 2 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 3535 [(3092,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 1 2 4 3 3),tP 1 (m4 0 1 1 1 2 3 3 4)])],
  .comb 3536 [(3300,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 3 3 2),tN 1 (m4 0 1 1 4 2 3 3 2),tN 1 (m4 0 1 1 3 2 4 3 2),tN 0 (m4 0 1 1 3 2 3 3 3)])],
  .comb 3537 [(3095,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 3 3 2),tN 1 (m4 0 3 1 2 2 3 3 2),tN 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m4 0 3 1 1 2 3 3 3)])],
  .comb 3538 [(3302,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 3 3 1),tN 1 (m4 0 1 1 4 2 3 3 1),tN 1 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 3539 [(3097,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 3 3 1),tN 1 (m4 0 3 1 2 2 3 3 1),tN 1 (m4 0 3 1 1 2 4 3 1),tN 0 (m4 0 3 1 1 2 3 3 2)])],
  .comb 3540 [(3304,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 2 2 2 3 4)])],
  .comb 3541 [(3099,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 2 3 3),tN 1 (m4 0 3 1 2 2 2 3 3),tN 1 (m4 0 3 1 1 2 3 3 3),tN 0 (m4 0 3 1 1 2 2 3 4)])],
  .comb 3542 [(3306,[tN 0 m0]),(694,[tN 1 (m4 0 2 1 3 2 1 3 3),tN 1 (m4 0 1 1 4 2 1 3 3),tN 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 3543 [(3101,[tN 0 m0]),(694,[tN 1 (m4 0 4 1 1 2 1 3 3),tN 1 (m4 0 3 1 2 2 1 3 3),tN 1 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 3 1 1 2 1 3 4)])],
  .comb 3544 [(3103,[tN 0 m0]),(694,[tP 4 (m3 0 4 2 1 3 1),tP 4 (m4 0 3 1 1 2 1 3 1)])],
  .comb 3545 [(3104,[tN 0 m0]),(694,[tP 1 (m3 1 2 2 3 3 1),tP 1 (m3 1 1 2 4 3 1)])],
  .comb 3546 [(3309,[tN 0 m0]),(694,[tN 0 (m2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 3547 [(3311,[tN 0 m0]),(694,[tN 1 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 3548 [(3107,[tN 0 m0]),(694,[tP 2 (m3 0 2 2 3 3 1),tP 1 (m3 0 2 2 2 3 2)])],
  .comb 3549 [(3109,[tN 0 m0]),(694,[tP 2 (m3 0 2 2 1 3 3),tP 1 (m2 0 2 3 4)])],
  .comb 3550 [(3160,[tN 0 m0]),(2303,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 3551 [(2747,[tN 0 m0]),(2303,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3552 [(2767,[tN 0 m0]),(2303,[tP 1 (m2 0 1 2 1),tP 1 (m2 0 1 3 1)])],
  .comb 3553 [(3005,[tN 0 m0]),(2303,[tP 2 (m3 1 1 2 1 3 2)])],
  .comb 3554 [(3209,[tN 0 m0]),(2303,[tN 1 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 3555 [(3334,[tN 0 m0]),(2909,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 3556 [(2913,[tN 0 m0]),(2909,[tP 1 (m1 1 1),tN 0 (m1 2 1)])],
  .comb 3557 [(3164,[tN 0 m0]),(2909,[tN 0 (m2 0 1 1 1)])],
  .comb 3558 [(2970,[tN 0 m0]),(2909,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 3559 [(2910,[tN 0 m0]),(2909,[tN 0 (m1 1 1)])],
  .comb 3560 [(2955,[tN 0 m0]),(2909,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3561 [(2956,[tN 0 m0]),(2909,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3562 [(2961,[tN 0 m0]),(2909,[tN 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 3563 [(2962,[tN 0 m0]),(2909,[tP 1 (m2 1 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 3564 [(2911,[tN 0 m0]),(2909,[tN 0 (m1 2 1)])],
  .comb 3565 [(3006,[tN 0 m0]),(2909,[tP 2 (m3 1 1 2 2 3 1)])],
  .comb 3566 [(2912,[tN 0 m0]),(2909,[tP 2 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 3567 [(3162,[tN 0 m0]),(2909,[tN 0 (m2 0 1 2 1)])],
  .comb 3568 [(3445,[tN 0 m0]),(2909,[tP 2 (m3 0 1 1 1 2 2)])],
  .comb 3569 [(2959,[tN 0 m0]),(2909,[tP 1 (m2 2 1 3 1)])],
  .comb 3570 [(3386,[tN 0 m0]),(3314,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 3571 [(3387,[tN 0 m0]),(3314,[tP 1 (m2 1 1 3 1)])],
  .comb 3572 [(3368,[tN 0 m0]),(3314,[tP 1 (m2 0 1 3 1)])],
  .comb 3573 [(3369,[tN 0 m0]),(3314,[tP 1 (m2 0 1 3 1)])],
  .comb 3574 [(3336,[tN 0 m0]),(3314,[tN 0 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 3575 [(3337,[tN 0 m0]),(3314,[tP 1 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])],
  .comb 3576 [(3315,[tN 0 m0]),(3314,[tN 0 (m1 0 1)])],
  .comb 3577 [(3389,[tN 0 m0]),(3314,[tN 1 (m2 0 1 3 1)])],
  .comb 3578 [(3375,[tN 0 m0]),(3314,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 3579 [(3376,[tN 0 m0]),(3314,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3580 [(3392,[tN 0 m0]),(3314,[tP 1 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 3581 [(3378,[tN 0 m0]),(3314,[tN 0 (m2 1 1 3 1)])],
  .comb 3582 [(3358,[tN 0 m0]),(3314,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 3583 [(3382,[tN 0 m0]),(3314,[tN 0 (m1 2 1)])],
  .comb 3584 [(3381,[tN 0 m0]),(3314,[tP 1 (m2 0 1 3 1)])],
  .comb 3585 [(3361,[tN 0 m0]),(3314,[tN 0 (m1 3 1)])],
  .comb 3586 [(3444,[tN 0 m0]),(3314,[tN 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 3587 [(3364,[tN 0 m0]),(3314,[tN 0 (m1 2 1)])],
  .comb 3588 [(3446,[tN 0 m0]),(3314,[tN 1 (m3 0 1 1 2 2 1)])],
  .comb 3589 [(2474,[tN 0 m0]),(2473,[tP 1 (m1 3 1)])],
  .comb 3590 [(2527,[tN 0 m0]),(2473,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 3591 [(2742,[tN 0 m0]),(2473,[tP 1 (m1 0 1)])],
  .comb 3592 [(2475,[tN 0 m0]),(2473,[tP 2 (m1 2 1)])],
  .comb 3593 [(3443,[tN 0 m0]),(2473,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3594 [(3008,[tN 0 m0]),(2473,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 3595 [(2952,[tN 0 m0]),(2473,[tP 1 (m2 2 1 3 1)])],
  .comb 3596 [(2476,[tN 0 m0]),(2473,[tN 0 (m1 2 1),tN 0 (m1 3 1)])],
  .comb 3597 [(3365,[tN 0 m0]),(2473,[tP 1 (m2 0 1 2 1)])],
  .divGuard 3598 3597 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 3599 [(2477,[tN 0 m0]),(2473,[tN 0 (m1 2 1),tP 1 (m1 3 1)])],
  .divInt 3600 3599 (2),
  .divGuard 3601 3600 2,
  .comb 3602 [(3367,[tN 0 m0]),(2473,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .divGuard 3603 3602 1,
  .comb 3604 [(2954,[tN 0 m0]),(2473,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3605 [(3373,[tN 0 m0]),(2473,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3606 [(3377,[tN 0 m0]),(2473,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 3607 [(2753,[tN 0 m0]),(2473,[tN 0 (m2 0 1 3 1)])],
  .comb 3608 [(2958,[tN 0 m0]),(2473,[tN 0 (m2 1 1 3 1)])],
  .comb 3609 [(3385,[tN 0 m0]),(2473,[tN 0 (m2 0 1 1 1)])],
  .comb 3610 [(2763,[tN 0 m0]),(2473,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 3611 [(2764,[tN 0 m0]),(2473,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3612 [(3388,[tN 0 m0]),(2473,[tN 0 (m2 0 1 2 1)])],
  .comb 3613 [(2713,[tN 0 m0]),(2473,[tN 0 (m2 0 1 2 1),tP 1 (m2 0 1 3 1)])],
  .divGuard 3614 3613 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 3615 [(3333,[tN 0 m0]),(2473,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 3616 [(2503,[tN 0 m0]),(2473,[tN 0 (m1 2 1),tP 1 (m1 3 1)])],
  .comb 3617 [(3335,[tN 0 m0]),(2473,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 3618 [(3398,[tN 0 m0]),(2473,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 3619 [(2691,[tN 0 m0]),(2690,[tN 0 m0])],
  .comb 3620 [(2692,[tN 0 m0]),(2690,[tN 0 (m1 3 1)])],
  .comb 3621 [(3144,[tN 0 m0]),(2690,[tP 1 (m1 3 1)])],
  .comb 3622 [(3355,[tN 0 m0]),(2690,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 3623 [(2693,[tN 0 m0]),(2690,[tP 2 (m1 1 1)])],
  .comb 3624 [(3212,[tN 0 m0]),(2690,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 3625 [(3447,[tN 0 m0]),(2690,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3626 [(3366,[tN 0 m0]),(2690,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 3627 [(2748,[tN 0 m0]),(2690,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3628 [(3374,[tN 0 m0]),(2690,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3629 [(2754,[tN 0 m0]),(2690,[tN 0 (m2 1 1 3 1)])],
  .comb 3630 [(2755,[tN 0 m0]),(2690,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 3631 [(3379,[tN 0 m0]),(2690,[tN 0 (m1 1 2)])],
  .comb 3632 [(3380,[tN 0 m0]),(2690,[tP 1 (m2 0 1 1 1)])],
  .comb 3633 [(3383,[tN 0 m0]),(2690,[tN 0 (m2 0 1 2 1)])],
  .comb 3634 [(3384,[tN 0 m0]),(2690,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 3635 [(2765,[tN 0 m0]),(2690,[tP 1 (m2 0 1 2 1)])],
  .comb 3636 [(2766,[tN 0 m0]),(2690,[tN 0 (m2 0 1 3 1)])],
  .comb 3637 [(3390,[tN 0 m0]),(2690,[tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 3638 [(3391,[tN 0 m0]),(2690,[tP 1 (m2 0 1 1 1),tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 3639 [(2771,[tN 0 m0]),(2690,[tP 1 (m2 0 1 2 1),tP 1 (m2 1 1 3 1)])],
  .comb 3640 [(3397,[tN 0 m0]),(2690,[tP 1 (m2 1 1 2 1)])],
  .comb 3641 [(2783,[tN 0 m0]),(2690,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3642 [(3111,[tP 1 m0]),(3110,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .divGuard 3643 3642 2,
  .comb 3644 [(3146,[tP 1 m0]),(3110,[tN 0 (m1 3 1)])],
  .comb 3645 [(3112,[tP 1 m0]),(3110,[tN 0 (m1 1 1)])],
  .divGuard 3646 3645 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 3647 [(3152,[tP 1 m0]),(3110,[tN 0 (m1 3 1)])],
  .comb 3648 [(3210,[tP 1 m0]),(3110,[tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3649 [(3113,[tP 1 m0]),(3110,[tN 0 (m1 1 1)])],
  .divGuard 3650 3649 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .divGuard 3651 3650 5,
  .comb 3652 [(3155,[tP 1 m0]),(3110,[tN 0 (m1 0 1)])],
  .comb 3653 [(3448,[tP 1 m0]),(3110,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3654 [(3156,[tP 1 m0]),(3110,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .divGuard 3655 3654 2,
  .comb 3656 [(3157,[tP 1 m0]),(3110,[tP 1 (m2 1 1 3 1)])],
  .divGuard 3657 3656 2,
  .comb 3658 [(3370,[tP 1 m0]),(3110,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 3659 [(3161,[tP 1 m0]),(3110,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3660 [(3165,[tP 1 m0]),(3110,[tP 1 (m2 1 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 3661 [(3393,[tP 1 m0]),(3110,[tP 1 (m2 0 1 1 1),tP 1 (m2 1 1 2 1)])],
  .comb 3662 [(3167,[tP 1 m0]),(3110,[tN 0 (m2 0 1 1 1),tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 3663 [(3412,[tN 0 m0]),(3651,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3664 [(3643,[tN 0 m0]),(3651,[tP 1 (m1 0 1)])],
  .divGuard 3665 3664 2,
  .comb 3666 [(3644,[tN 0 m0]),(3651,[tN 0 (m2 2 1 3 1),tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 3667 [(3357,[tN 0 m0]),(3651,[tP 1 (m2 2 1 3 1)])],
  .comb 3668 [(3204,[tN 0 m0]),(3651,[tN 0 (m2 0 1 3 2)])],
  .comb 3669 [(3648,[tN 0 m0]),(3651,[tN 1 (m3 0 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3670 [(3653,[tN 0 m0]),(3651,[tP 2 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 3671 [(3657,[tN 0 m0]),(3651,[tN 0 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 3672 [(3458,[tN 0 m0]),(3651,[tP 2 (m3 0 2 1 1 3 1),tP 2 (m3 0 1 1 2 3 1)])],
  .comb 3673 [(3658,[tN 0 m0]),(3651,[tN 0 (m2 1 2 2 1)])],
  .comb 3674 [(3659,[tN 0 m0]),(3651,[tP 2 (m3 0 2 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 3675 [(3481,[tN 0 m0]),(3651,[tP 2 (m3 0 2 1 2 3 1),tP 2 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3676 [(3323,[tN 0 m0]),(3651,[tP 1 (m2 0 1 1 1)])],
  .comb 3677 [(3124,[tN 0 m0]),(3651,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3678 [(3660,[tN 0 m0]),(3651,[tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 3679 [(3127,[tN 0 m0]),(3651,[tP 2 (m2 0 2 3 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3680 [(3661,[tN 0 m0]),(3651,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1)])],
  .comb 3681 [(3662,[tN 0 m0]),(3651,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1)])],
  .comb 3682 [(3129,[tN 0 m0]),(3651,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 3683 [(3402,[tN 0 m0]),(3651,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3684 [(2944,[tN 0 m0]),(2304,[tP 1 (m1 1 1)])],
  .comb 3685 [(3143,[tN 0 m0]),(2304,[tN 0 (m1 0 1)])],
  .comb 3686 [(3024,[tN 0 m0]),(2304,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 3687 [(3231,[tN 0 m0]),(2304,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3688 [(2870,[tN 0 m0]),(2304,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3689 [(3269,[tN 0 m0]),(2304,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3690 [(3198,[tN 0 m0]),(2304,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 3691 [(3490,[tN 0 m0]),(2304,[tP 1 (m2 0 1 3 1)])],
  .comb 3692 [(2314,[tN 0 m0]),(2304,[tN 0 (m1 2 1)])],
  .comb 3693 [(3228,[tN 0 m0]),(2304,[tN 0 (m2 0 1 2 1)])],
  .comb 3694 [(3018,[tN 0 m0]),(2304,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 3695 [(3472,[tN 0 m0]),(2304,[tN 0 (m2 0 1 1 1)])],
  .comb 3696 [(3473,[tN 0 m0]),(2304,[tN 0 (m2 1 1 3 1)])],
  .comb 3697 [(3690,[tP 1 m0]),(3692,[tP 1 m0])],
  .comb 3698 [(3474,[tP 1 m0]),(2305,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 3699 [(3475,[tP 1 m0]),(2305,[tP 1 (m2 1 1 2 1)])],
  .comb 3700 [(2614,[tP 1 m0]),(2305,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3701 [(2945,[tP 1 m0]),(2305,[tP 1 (m1 1 1)])],
  .comb 3702 [(3145,[tP 1 m0]),(2305,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 3703 [(2835,[tP 1 m0]),(2305,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3704 [(3688,[tP 1 m0]),(2305,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3705 [(3491,[tP 1 m0]),(2305,[tN 0 (m2 0 1 2 1)])],
  .comb 3706 [(2873,[tP 1 m0]),(2305,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 3707 [(3200,[tP 1 m0]),(2305,[tP 1 (m1 3 1)])],
  .comb 3708 [(2315,[tP 1 m0]),(2305,[tN 0 (m1 3 1)])],
  .comb 3709 [(3394,[tP 1 m0]),(2305,[tP 1 m0])],
  .divGuard 3710 3709 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 3711 [(2820,[tP 1 m0]),(2305,[tP 1 (m2 0 1 3 1)])],
  .comb 3712 [(2601,[tP 1 m0]),(2305,[tN 0 (m2 1 1 3 1)])],
  .comb 3713 [(3707,[tN 0 m0]),(3708,[tN 0 m0])],
  .comb 3714 [(3048,[tN 0 m0]),(2478,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 3715 [(3516,[tN 0 m0]),(2478,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3716 [(3501,[tN 0 m0]),(2478,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3717 [(3467,[tN 0 m0]),(2478,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3718 [(3427,[tN 0 m0]),(2478,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 3719 [(3254,[tN 0 m0]),(2478,[tN 0 (m2 0 1 3 1)])],
  .comb 3720 [(2942,[tN 0 m0]),(2478,[tP 1 (m1 2 1)])],
  .comb 3721 [(3011,[tN 0 m0]),(2478,[tP 1 (m2 1 1 2 1)])],
  .comb 3722 [(3461,[tN 0 m0]),(2478,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 3723 [(3236,[tN 0 m0]),(2478,[tP 1 (m2 0 1 2 1)])],
  .comb 3724 [(2490,[tN 0 m0]),(2478,[tP 1 (m1 1 1)])],
  .comb 3725 [(3351,[tN 0 m0]),(2478,[tP 1 (m1 0 1)])],
  .comb 3726 [(3235,[tN 0 m0]),(2478,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 3727 [(3718,[tN 0 m0]),(3724,[tP 1 (m1 3 1)])],
  .divGuard 3728 3727 2,
  .comb 3729 [(2822,[tN 0 m0]),(2479,[tN 0 (m2 0 1 3 1)])],
  .comb 3730 [(2632,[tN 0 m0]),(2479,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 3731 [(3712,[tN 0 m0]),(2479,[tN 0 (m2 2 1 3 1)])],
  .comb 3732 [(2881,[tN 0 m0]),(2479,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3733 [(3237,[tN 0 m0]),(2479,[tN 0 (m2 1 1 2 1)])],
  .comb 3734 [(3716,[tN 0 m0]),(2479,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 3735 [(3253,[tN 0 m0]),(2479,[tN 0 (m2 0 1 2 1)])],
  .comb 3736 [(2837,[tN 0 m0]),(2479,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3737 [(3482,[tN 0 m0]),(2479,[tP 1 (m2 0 1 1 1)])],
  .comb 3738 [(2491,[tN 0 m0]),(2479,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 3739 [(2947,[tN 0 m0]),(2479,[tP 1 (m1 2 1)])],
  .comb 3740 [(3356,[tN 0 m0]),(2479,[tP 1 (m1 0 1)])],
  .comb 3741 [(3434,[tN 0 m0]),(2479,[tP 1 (m2 2 1 3 1)])],
  .comb 3742 [(3741,[tN 0 m0]),(3738,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 3743 [(3250,[tN 0 m0]),(2694,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3744 [(3488,[tN 0 m0]),(2694,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3745 [(3514,[tN 0 m0]),(2694,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3746 [(3425,[tN 0 m0]),(2694,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 3747 [(3035,[tN 0 m0]),(2694,[tP 1 (m2 1 1 2 1)])],
  .comb 3748 [(3050,[tN 0 m0]),(2694,[tN 0 (m2 1 1 3 1)])],
  .comb 3749 [(3216,[tN 0 m0]),(2694,[tN 0 (m2 0 1 2 1)])],
  .comb 3750 [(3499,[tN 0 m0]),(2694,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 3751 [(3138,[tN 0 m0]),(2694,[tN 0 (m1 2 1)])],
  .comb 3752 [(3349,[tN 0 m0]),(2694,[tN 0 (m1 1 1)])],
  .comb 3753 [(3030,[tN 0 m0]),(2694,[tP 1 (m2 2 1 3 1)])],
  .comb 3754 [(2969,[tN 0 m0]),(2694,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 3755 [(2702,[tN 0 m0]),(2694,[tP 1 (m1 0 1)])],
  .comb 3756 [(3451,[tN 0 m0]),(2694,[tN 0 (m2 0 1 1 1)])],
  .comb 3757 [(3746,[tN 0 m0]),(3755,[tN 0 (m1 3 1)])],
  .comb 3758 [(3729,[tP 1 m0]),(2695,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 3759 [(3436,[tP 1 m0]),(2695,[tN 0 (m2 0 1 3 1)])],
  .comb 3760 [(2849,[tP 1 m0]),(2695,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3761 [(2851,[tP 1 m0]),(2695,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3762 [(2883,[tP 1 m0]),(2695,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 3763 [(3149,[tP 1 m0]),(2695,[tP 1 (m1 2 1)])],
  .comb 3764 [(3359,[tP 1 m0]),(2695,[tN 0 (m1 1 1)])],
  .comb 3765 [(3750,[tP 1 m0]),(2695,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3766 [(3246,[tP 1 m0]),(2695,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 3767 [(3257,[tP 1 m0]),(2695,[tN 0 (m2 0 1 2 1)])],
  .comb 3768 [(3711,[tP 1 m0]),(2695,[tP 1 (m2 2 1 3 1)])],
  .comb 3769 [(3401,[tP 1 m0]),(2695,[tN 0 m0])],
  .comb 3770 [(3483,[tP 1 m0]),(2695,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 3771 [(2703,[tP 1 m0]),(2695,[tN 0 (m1 3 1)])],
  .comb 3772 [(3759,[tN 0 m0]),(3771,[tP 1 (m1 0 1)])],
  .comb 3773 [(3023,[tP 1 m0]),(2914,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3774 [(3500,[tP 1 m0]),(2914,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 3775 [(2852,[tP 1 m0]),(2914,[tP 1 (m2 0 1 3 1)])],
  .comb 3776 [(3352,[tP 1 m0]),(2914,[tP 1 (m1 0 1)])],
  .comb 3777 [(3243,[tP 1 m0]),(2914,[tN 0 (m2 0 1 2 1)])],
  .comb 3778 [(3428,[tP 1 m0]),(2914,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 3779 [(3721,[tP 1 m0]),(2914,[tN 0 (m2 1 1 3 1)])],
  .comb 3780 [(3470,[tP 1 m0]),(2914,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3781 [(3504,[tP 1 m0]),(2914,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3782 [(3462,[tP 1 m0]),(2914,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 3783 [(2838,[tP 1 m0]),(2914,[tP 1 (m2 2 1 3 1)])],
  .comb 3784 [(2521,[tP 1 m0]),(2914,[tP 1 (m1 3 1)])],
  .comb 3785 [(2922,[tP 1 m0]),(2914,[tP 1 (m1 1 1)])],
  .comb 3786 [(3778,[tP 1 m0]),(3785,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 3787 [(2839,[tP 1 m0]),(2915,[tN 0 (m2 1 1 3 1)])],
  .comb 3788 [(2774,[tP 1 m0]),(2915,[tN 0 (m1 1 1)])],
  .comb 3789 [(3218,[tP 1 m0]),(2915,[tP 1 (m2 0 1 2 1)])],
  .comb 3790 [(3025,[tP 1 m0]),(2915,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 3791 [(3774,[tP 1 m0]),(2915,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3792 [(3694,[tP 1 m0]),(2915,[tP 1 (m2 2 1 3 1)])],
  .comb 3793 [(2853,[tP 1 m0]),(2915,[tN 0 (m2 0 1 3 1)])],
  .comb 3794 [(3234,[tP 1 m0]),(2915,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 3795 [(2525,[tP 1 m0]),(2915,[tP 1 (m1 3 1)])],
  .comb 3796 [(3399,[tP 1 m0]),(2915,[tP 1 m0])],
  .divGuard 3797 3796 1,
  .comb 3798 [(3353,[tP 1 m0]),(2915,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 3799 [(3479,[tP 1 m0]),(2915,[tP 1 (m2 0 1 1 1)])],
  .comb 3800 [(3431,[tP 1 m0]),(2915,[tP 1 (m1 2 1)])],
  .comb 3801 [(3273,[tP 1 m0]),(2915,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3802 [(2923,[tP 1 m0]),(2915,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 3803 [(3800,[tP 1 m0]),(3802,[tN 0 m0])],
  .comb 3804 [(3515,[tN 0 m0]),(3114,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3805 [(3452,[tN 0 m0]),(3114,[tN 0 (m2 0 1 1 1)])],
  .comb 3806 [(3036,[tN 0 m0]),(3114,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 3807 [(3230,[tN 0 m0]),(3114,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3808 [(3489,[tN 0 m0]),(3114,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3809 [(3498,[tN 0 m0]),(3114,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3810 [(3051,[tN 0 m0]),(3114,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 3811 [(3426,[tN 0 m0]),(3114,[tP 1 (m2 0 1 2 1)])],
  .comb 3812 [(2727,[tN 0 m0]),(3114,[tP 1 (m1 3 1)])],
  .comb 3813 [(3350,[tN 0 m0]),(3114,[tN 0 (m1 1 1)])],
  .comb 3814 [(2619,[tN 0 m0]),(3114,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 3815 [(3749,[tN 0 m0]),(3114,[tP 1 (m2 0 1 3 1)])],
  .comb 3816 [(3677,[tN 0 m0]),(3114,[tP 1 (m1 0 1)])],
  .comb 3817 [(3811,[tN 0 m0]),(3816,[tP 1 (m1 2 1)])],
  .comb 3818 [(3125,[tN 0 m0]),(3115,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 3819 [(3789,[tN 0 m0]),(3115,[tP 1 (m2 1 1 2 1)])],
  .comb 3820 [(3279,[tN 0 m0]),(3115,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3821 [(3480,[tN 0 m0]),(3115,[tP 1 (m2 0 1 1 1)])],
  .comb 3822 [(3252,[tN 0 m0]),(3115,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 3823 [(3809,[tN 0 m0]),(3115,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3824 [(3232,[tN 0 m0]),(3115,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3825 [(2841,[tN 0 m0]),(3115,[tP 1 (m2 1 1 3 1)])],
  .comb 3826 [(2858,[tN 0 m0]),(3115,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 3827 [(2738,[tN 0 m0]),(3115,[tP 1 (m1 3 1)])],
  .comb 3828 [(3400,[tN 0 m0]),(3115,[tP 1 m0])],
  .comb 3829 [(3354,[tN 0 m0]),(3115,[tN 0 (m1 1 1)])],
  .comb 3830 [(3693,[tN 0 m0]),(3115,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 3831 [(3432,[tN 0 m0]),(3115,[tN 0 (m2 0 1 2 1)])],
  .comb 3832 [(3831,[tN 0 m0]),(3818,[tN 0 (m1 0 1)])],
  .comb 3833 [(3324,[tP 1 m0]),(3316,[tP 1 (m1 0 1)])],
  .comb 3834 [(3805,[tP 1 m0]),(3316,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 3835 [(3037,[tP 1 m0]),(3316,[tP 1 (m2 1 1 2 1)])],
  .comb 3836 [(2636,[tP 1 m0]),(3316,[tN 0 (m2 1 1 3 1)])],
  .comb 3837 [(2564,[tP 1 m0]),(3316,[tP 1 m0])],
  .divGuard 3838 3837 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 3839 [(3193,[tP 1 m0]),(3316,[tP 1 (m1 0 1)])],
  .comb 3840 [(3466,[tP 1 m0]),(3316,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3841 [(3469,[tP 1 m0]),(3316,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3842 [(3502,[tP 1 m0]),(3316,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk7 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step7_ok : checkStepChunk bank (deg3Guards 1) stepChunk7 = true := by
  unfold stepChunk7 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
