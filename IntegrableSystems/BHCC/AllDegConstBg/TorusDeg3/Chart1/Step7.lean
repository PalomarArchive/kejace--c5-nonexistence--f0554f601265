module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step7_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step7_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step7_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step7_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step7_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step7_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step7_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step7_sub0 : List BankStep := [
  .comb 3443 [(2596,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 2 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 3)])],
  .comb 3444 [(2814,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 3 3 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 4 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 1)])],
  .comb 3445 [(3007,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 2 2 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 4)])],
  .comb 3446 [(3211,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 3 2 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 4 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub0 = true := by decide +kernel

def _p_Chart1_Step7_sub1 : List BankStep := [
  .comb 3447 [(2816,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 2 1 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 2 3 3)])],
  .comb 3448 [(3213,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 1 1 2 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 2 2 3)])],
  .comb 3449 [(3214,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 2)])],
  .comb 3450 [(3009,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub1 = true := by decide +kernel

def _p_Chart1_Step7_sub2 : List BankStep := [
  .comb 3451 [(2821,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 2)])],
  .comb 3452 [(3217,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 1)])],
  .comb 3453 [(2826,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 2)])],
  .comb 3454 [(3221,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub2 = true := by decide +kernel

def _p_Chart1_Step7_sub3 : List BankStep := [
  .comb 3455 [(2830,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 2 1 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 3 3 2)])],
  .comb 3456 [(3224,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 1)])],
  .comb 3457 [(2831,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 1)])],
  .comb 3458 [(2833,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub3 = true := by decide +kernel

def _p_Chart1_Step7_sub4 : List BankStep := [
  .comb 3459 [(3226,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 1)])],
  .comb 3460 [(3227,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 2 1 2 2 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 3 2 2)])],
  .comb 3461 [(2611,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 2 3 2)])],
  .comb 3462 [(3019,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub4 = true := by decide +kernel

def _p_Chart1_Step7_sub5 : List BankStep := [
  .comb 3463 [(3020,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 3 3 1)])],
  .comb 3464 [(2612,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 1)])],
  .comb 3465 [(3022,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 1)])],
  .comb 3466 [(2836,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub5 = true := by decide +kernel

def _p_Chart1_Step7_sub6 : List BankStep := [
  .comb 3467 [(2615,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 2 3 3)])],
  .comb 3468 [(2616,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 4 1 1 2 1 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 2)])],
  .comb 3469 [(3233,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 1)])],
  .comb 3470 [(3026,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub6 = true := by decide +kernel

def _p_Chart1_Step7_sub7 : List BankStep := [
  .comb 3471 [(3027,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 1)])],
  .comb 3472 [(2621,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 2 3 2)])],
  .comb 3473 [(2622,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 3)])],
  .comb 3474 [(3039,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub7 = true := by decide +kernel

def _p_Chart1_Step7_sub8 : List BankStep := [
  .comb 3475 [(3040,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 4 3 1)])],
  .comb 3476 [(2628,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 1 2 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 1 3 3)])],
  .comb 3477 [(2845,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 3 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 4 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 2)])],
  .comb 3478 [(2629,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 4 1 1 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 3 1 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub8 = true := by decide +kernel

def _p_Chart1_Step7_sub9 : List BankStep := [
  .comb 3479 [(2846,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 1)])],
  .comb 3480 [(2630,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 1 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 1)])],
  .comb 3481 [(2847,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 2 3 1)])],
  .comb 3482 [(3248,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub9 = true := by decide +kernel

def _p_Chart1_Step7_sub10 : List BankStep := [
  .comb 3483 [(3044,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 4 1 1 2 1 3 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 1)])],
  .comb 3484 [(3045,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 2 3 1)])],
  .comb 3485 [(3046,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 2 1 2 2 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 2 1 1 2 4)])],
  .comb 3486 [(3249,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 3 2 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 4 2 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 3 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub10 = true := by decide +kernel

def _p_Chart1_Step7_sub11 : List BankStep := [
  .comb 3487 [(3047,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 4 1 1 2 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 3 1 2 2 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 3 1 1 2 3)])],
  .comb 3488 [(2850,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 3)])],
  .comb 3489 [(3251,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 1)])],
  .comb 3490 [(2857,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub11 = true := by decide +kernel

def _p_Chart1_Step7_sub12 : List BankStep := [
  .comb 3491 [(3256,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 3 3 1)])],
  .comb 3492 [(2861,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 2 2 1 3 3)])],
  .comb 3493 [(2641,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 2 3 3)])],
  .comb 3494 [(3261,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub12 = true := by decide +kernel

def _p_Chart1_Step7_sub13 : List BankStep := [
  .comb 3495 [(3057,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 3 3 1)])],
  .comb 3496 [(3263,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 3 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 2 2 3 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 2 2 2 3 3)])],
  .comb 3497 [(3058,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 3 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 2 3 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 2 2 3 3)])],
  .comb 3498 [(3265,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub13 = true := by decide +kernel

def _p_Chart1_Step7_sub14 : List BankStep := [
  .comb 3499 [(3266,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2)])],
  .comb 3500 [(3060,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 2)])],
  .comb 3501 [(3061,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 2)])],
  .comb 3502 [(3267,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub14 = true := by decide +kernel

def _p_Chart1_Step7_sub15 : List BankStep := [
  .comb 3503 [(3268,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 3)])],
  .comb 3504 [(3062,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 4 3 2)])],
  .comb 3505 [(3063,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 3)])],
  .comb 3506 [(3067,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub15 = true := by decide +kernel

def _p_Chart1_Step7_sub16 : List BankStep := [
  .comb 3507 [(3272,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 2 3 3)])],
  .comb 3508 [(3275,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 3)])],
  .comb 3509 [(3070,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 2)])],
  .comb 3510 [(3071,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 4 1 1 2 1 3 2),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub16 = true := by decide +kernel

def _p_Chart1_Step7_sub17 : List BankStep := [
  .comb 3511 [(3072,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 4 3 1)])],
  .comb 3512 [(3276,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2)])],
  .comb 3513 [(3073,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 2)])],
  .comb 3514 [(3277,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub17 = true := by decide +kernel

def _p_Chart1_Step7_sub18 : List BankStep := [
  .comb 3515 [(3278,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 2)])],
  .comb 3516 [(3074,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 3)])],
  .comb 3517 [(3280,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 3)])],
  .comb 3518 [(3281,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub18 = true := by decide +kernel

def _p_Chart1_Step7_sub19 : List BankStep := [
  .comb 3519 [(3283,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 4),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 3 2 1 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 1 2 2 2 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 2 2 1 3 4)])],
  .comb 3520 [(3079,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 1)])],
  .comb 3521 [(3080,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 1)])],
  .comb 3522 [(3286,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub19 = true := by decide +kernel

def _p_Chart1_Step7_sub20 : List BankStep := [
  .comb 3523 [(3081,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 2)])],
  .comb 3524 [(3287,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 2 1 3 2)])],
  .comb 3525 [(3289,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 2 2 3 1)])],
  .comb 3526 [(3290,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub20 = true := by decide +kernel

def _p_Chart1_Step7_sub21 : List BankStep := [
  .comb 3527 [(3291,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 2 2 3 3 2)])],
  .comb 3528 [(3083,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 3 3 3)])],
  .comb 3529 [(3084,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 3 3 2)])],
  .comb 3530 [(3085,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 2 2 2 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 2 2 1 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub21 = true := by decide +kernel

def _p_Chart1_Step7_sub22 : List BankStep := [
  .comb 3531 [(3295,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 2 2 2 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 3 3 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 2 3 3)])],
  .comb 3532 [(3296,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 2)])],
  .comb 3533 [(3089,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 2)])],
  .comb 3534 [(3091,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub22 = true := by decide +kernel

def _p_Chart1_Step7_sub23 : List BankStep := [
  .comb 3535 [(3092,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 3 3 4)])],
  .comb 3536 [(3300,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 3)])],
  .comb 3537 [(3095,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 3 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 3)])],
  .comb 3538 [(3302,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub23 = true := by decide +kernel

def _p_Chart1_Step7_sub24 : List BankStep := [
  .comb 3539 [(3097,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 3 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 2)])],
  .comb 3540 [(3304,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 2 3 4)])],
  .comb 3541 [(3099,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 2 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 4)])],
  .comb 3542 [(3306,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub24 = true := by decide +kernel

def _p_Chart1_Step7_sub25 : List BankStep := [
  .comb 3543 [(3101,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 4 1 1 2 1 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 3 1 1 2 1 3 4)])],
  .comb 3544 [(3103,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 4 (_p_Chart1_Step7_m3 0 4 2 1 3 1),_p_Chart1_Step7_tP 4 (_p_Chart1_Step7_m4 0 3 1 1 2 1 3 1)])],
  .comb 3545 [(3104,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 2 2 3 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 4 3 1)])],
  .comb 3546 [(3309,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub25 = true := by decide +kernel

def _p_Chart1_Step7_sub26 : List BankStep := [
  .comb 3547 [(3311,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 1 1 2 4 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 3 3 2)])],
  .comb 3548 [(3107,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 2 3 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 2 2 2 3 2)])],
  .comb 3549 [(3109,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(694,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 2 1 3 3),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 2 3 4)])],
  .comb 3550 [(3160,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2303,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub26 = true := by decide +kernel

def _p_Chart1_Step7_sub27 : List BankStep := [
  .comb 3551 [(2747,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2303,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3552 [(2767,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2303,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3553 [(3005,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2303,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 1 1 2 1 3 2)])],
  .comb 3554 [(3209,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2303,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub27 = true := by decide +kernel

def _p_Chart1_Step7_sub28 : List BankStep := [
  .comb 3555 [(3334,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3556 [(2913,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 1 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3557 [(3164,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3558 [(2970,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub28 = true := by decide +kernel

def _p_Chart1_Step7_sub29 : List BankStep := [
  .comb 3559 [(2910,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3560 [(2955,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3561 [(2956,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3562 [(2961,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub29 = true := by decide +kernel

def _p_Chart1_Step7_sub30 : List BankStep := [
  .comb 3563 [(2962,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3564 [(2911,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3565 [(3006,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 1 1 2 2 3 1)])],
  .comb 3566 [(2912,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub30 = true := by decide +kernel

def _p_Chart1_Step7_sub31 : List BankStep := [
  .comb 3567 [(3162,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3568 [(3445,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 1 2 2)])],
  .comb 3569 [(2959,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2909,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3570 [(3386,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub31 = true := by decide +kernel

def _p_Chart1_Step7_sub32 : List BankStep := [
  .comb 3571 [(3387,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3572 [(3368,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3573 [(3369,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3574 [(3336,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub32 = true := by decide +kernel

def _p_Chart1_Step7_sub33 : List BankStep := [
  .comb 3575 [(3337,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3576 [(3315,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3577 [(3389,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3578 [(3375,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub33 = true := by decide +kernel

def _p_Chart1_Step7_sub34 : List BankStep := [
  .comb 3579 [(3376,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3580 [(3392,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3581 [(3378,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3582 [(3358,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub34 = true := by decide +kernel

def _p_Chart1_Step7_sub35 : List BankStep := [
  .comb 3583 [(3382,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3584 [(3381,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3585 [(3361,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3586 [(3444,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub35 = true := by decide +kernel

def _p_Chart1_Step7_sub36 : List BankStep := [
  .comb 3587 [(3364,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3588 [(3446,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3314,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 1 1 2 2 1)])],
  .comb 3589 [(2474,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3590 [(2527,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub36 = true := by decide +kernel

def _p_Chart1_Step7_sub37 : List BankStep := [
  .comb 3591 [(2742,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3592 [(2475,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3593 [(3443,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3594 [(3008,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub37 = true := by decide +kernel

def _p_Chart1_Step7_sub38 : List BankStep := [
  .comb 3595 [(2952,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3596 [(2476,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3597 [(3365,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .divGuard 3598 3597 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub38 = true := by decide +kernel

def _p_Chart1_Step7_sub39 : List BankStep := [
  .comb 3599 [(2477,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .divInt 3600 3599 (2),
  .divGuard 3601 3600 2,
  .comb 3602 [(3367,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub39 = true := by decide +kernel

def _p_Chart1_Step7_sub40 : List BankStep := [
  .divGuard 3603 3602 1,
  .comb 3604 [(2954,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3605 [(3373,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3606 [(3377,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub40 = true := by decide +kernel

def _p_Chart1_Step7_sub41 : List BankStep := [
  .comb 3607 [(2753,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3608 [(2958,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3609 [(3385,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3610 [(2763,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub41 = true := by decide +kernel

def _p_Chart1_Step7_sub42 : List BankStep := [
  .comb 3611 [(2764,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3612 [(3388,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3613 [(2713,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .divGuard 3614 3613 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub42 = true := by decide +kernel

def _p_Chart1_Step7_sub43 : List BankStep := [
  .comb 3615 [(3333,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3616 [(2503,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3617 [(3335,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3618 [(3398,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2473,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub43 = true := by decide +kernel

def _p_Chart1_Step7_sub44 : List BankStep := [
  .comb 3619 [(2691,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0])],
  .comb 3620 [(2692,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3621 [(3144,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3622 [(3355,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub44 = true := by decide +kernel

def _p_Chart1_Step7_sub45 : List BankStep := [
  .comb 3623 [(2693,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3624 [(3212,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 2)])],
  .comb 3625 [(3447,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 2 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3626 [(3366,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub45 = true := by decide +kernel

def _p_Chart1_Step7_sub46 : List BankStep := [
  .comb 3627 [(2748,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3628 [(3374,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3629 [(2754,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3630 [(2755,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub46 = true := by decide +kernel

def _p_Chart1_Step7_sub47 : List BankStep := [
  .comb 3631 [(3379,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 2)])],
  .comb 3632 [(3380,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3633 [(3383,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3634 [(3384,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub47 = true := by decide +kernel

def _p_Chart1_Step7_sub48 : List BankStep := [
  .comb 3635 [(2765,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3636 [(2766,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3637 [(3390,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 2),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3638 [(3391,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub48 = true := by decide +kernel

def _p_Chart1_Step7_sub49 : List BankStep := [
  .comb 3639 [(2771,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3640 [(3397,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3641 [(2783,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2690,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3642 [(3111,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub49 = true := by decide +kernel

def _p_Chart1_Step7_sub50 : List BankStep := [
  .divGuard 3643 3642 2,
  .comb 3644 [(3146,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3645 [(3112,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .divGuard 3646 3645 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub50 = true := by decide +kernel

def _p_Chart1_Step7_sub51 : List BankStep := [
  .comb 3647 [(3152,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3648 [(3210,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3649 [(3113,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .divGuard 3650 3649 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub51 = true := by decide +kernel

def _p_Chart1_Step7_sub52 : List BankStep := [
  .divGuard 3651 3650 5,
  .comb 3652 [(3155,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3653 [(3448,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 2 2 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 2)])],
  .comb 3654 [(3156,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub52 = true := by decide +kernel

def _p_Chart1_Step7_sub53 : List BankStep := [
  .divGuard 3655 3654 2,
  .comb 3656 [(3157,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .divGuard 3657 3656 2,
  .comb 3658 [(3370,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub53 = true := by decide +kernel

def _p_Chart1_Step7_sub54 : List BankStep := [
  .comb 3659 [(3161,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3660 [(3165,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3661 [(3393,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3662 [(3167,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3110,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub54 = true := by decide +kernel

def _p_Chart1_Step7_sub55 : List BankStep := [
  .comb 3663 [(3412,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3664 [(3643,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .divGuard 3665 3664 2,
  .comb 3666 [(3644,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub55 = true := by decide +kernel

def _p_Chart1_Step7_sub56 : List BankStep := [
  .comb 3667 [(3357,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3668 [(3204,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 2)])],
  .comb 3669 [(3648,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 1 (_p_Chart1_Step7_m3 0 2 2 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 2)])],
  .comb 3670 [(3653,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 1 2 2),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub56 = true := by decide +kernel

def _p_Chart1_Step7_sub57 : List BankStep := [
  .comb 3671 [(3657,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3672 [(3458,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 1 3 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 2 3 1)])],
  .comb 3673 [(3658,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 2 2 1)])],
  .comb 3674 [(3659,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 2 1 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub57 = true := by decide +kernel

def _p_Chart1_Step7_sub58 : List BankStep := [
  .comb 3675 [(3481,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 2 1 2 3 1),_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m3 0 1 1 3 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 2 2 1 3 1)])],
  .comb 3676 [(3323,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3677 [(3124,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3678 [(3660,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub58 = true := by decide +kernel

def _p_Chart1_Step7_sub59 : List BankStep := [
  .comb 3679 [(3127,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 2 (_p_Chart1_Step7_m2 0 2 3 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3680 [(3661,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 2 2 1)])],
  .comb 3681 [(3662,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1),_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 2 2 1)])],
  .comb 3682 [(3129,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub59 = true := by decide +kernel

def _p_Chart1_Step7_sub60 : List BankStep := [
  .comb 3683 [(3402,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3651,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 2 3 1),_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3684 [(2944,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3685 [(3143,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3686 [(3024,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub60 = true := by decide +kernel

def _p_Chart1_Step7_sub61 : List BankStep := [
  .comb 3687 [(3231,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3688 [(2870,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3689 [(3269,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3690 [(3198,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub61 = true := by decide +kernel

def _p_Chart1_Step7_sub62 : List BankStep := [
  .comb 3691 [(3490,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3692 [(2314,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3693 [(3228,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3694 [(3018,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub62 = true := by decide +kernel

def _p_Chart1_Step7_sub63 : List BankStep := [
  .comb 3695 [(3472,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3696 [(3473,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2304,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3697 [(3690,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3692,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0])],
  .comb 3698 [(3474,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub63 = true := by decide +kernel

def _p_Chart1_Step7_sub64 : List BankStep := [
  .comb 3699 [(3475,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3700 [(2614,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3701 [(2945,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3702 [(3145,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub64 = true := by decide +kernel

def _p_Chart1_Step7_sub65 : List BankStep := [
  .comb 3703 [(2835,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3704 [(3688,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3705 [(3491,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3706 [(2873,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub65 = true := by decide +kernel

def _p_Chart1_Step7_sub66 : List BankStep := [
  .comb 3707 [(3200,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3708 [(2315,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3709 [(3394,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0])],
  .divGuard 3710 3709 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub66 = true := by decide +kernel

def _p_Chart1_Step7_sub67 : List BankStep := [
  .comb 3711 [(2820,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3712 [(2601,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2305,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3713 [(3707,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3708,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0])],
  .comb 3714 [(3048,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub67 = true := by decide +kernel

def _p_Chart1_Step7_sub68 : List BankStep := [
  .comb 3715 [(3516,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3716 [(3501,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3717 [(3467,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3718 [(3427,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub68 = true := by decide +kernel

def _p_Chart1_Step7_sub69 : List BankStep := [
  .comb 3719 [(3254,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3720 [(2942,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3721 [(3011,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3722 [(3461,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub69 = true := by decide +kernel

def _p_Chart1_Step7_sub70 : List BankStep := [
  .comb 3723 [(3236,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3724 [(2490,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3725 [(3351,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3726 [(3235,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2478,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub70 = true := by decide +kernel

def _p_Chart1_Step7_sub71 : List BankStep := [
  .comb 3727 [(3718,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3724,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .divGuard 3728 3727 2,
  .comb 3729 [(2822,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3730 [(2632,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub71 = true := by decide +kernel

def _p_Chart1_Step7_sub72 : List BankStep := [
  .comb 3731 [(3712,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3732 [(2881,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3733 [(3237,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3734 [(3716,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub72 = true := by decide +kernel

def _p_Chart1_Step7_sub73 : List BankStep := [
  .comb 3735 [(3253,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3736 [(2837,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3737 [(3482,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3738 [(2491,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub73 = true := by decide +kernel

def _p_Chart1_Step7_sub74 : List BankStep := [
  .comb 3739 [(2947,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3740 [(3356,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3741 [(3434,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2479,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3742 [(3741,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3738,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub74 = true := by decide +kernel

def _p_Chart1_Step7_sub75 : List BankStep := [
  .comb 3743 [(3250,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3744 [(3488,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3745 [(3514,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3746 [(3425,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub75 = true := by decide +kernel

def _p_Chart1_Step7_sub76 : List BankStep := [
  .comb 3747 [(3035,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3748 [(3050,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3749 [(3216,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3750 [(3499,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub76 = true := by decide +kernel

def _p_Chart1_Step7_sub77 : List BankStep := [
  .comb 3751 [(3138,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3752 [(3349,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3753 [(3030,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3754 [(2969,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub77 = true := by decide +kernel

def _p_Chart1_Step7_sub78 : List BankStep := [
  .comb 3755 [(2702,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3756 [(3451,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(2694,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3757 [(3746,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3755,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3758 [(3729,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub78 = true := by decide +kernel

def _p_Chart1_Step7_sub79 : List BankStep := [
  .comb 3759 [(3436,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3760 [(2849,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3761 [(2851,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3762 [(2883,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub79 = true := by decide +kernel

def _p_Chart1_Step7_sub80 : List BankStep := [
  .comb 3763 [(3149,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3764 [(3359,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3765 [(3750,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3766 [(3246,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub80 = true := by decide +kernel

def _p_Chart1_Step7_sub81 : List BankStep := [
  .comb 3767 [(3257,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3768 [(3711,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3769 [(3401,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0])],
  .comb 3770 [(3483,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub81 = true := by decide +kernel

def _p_Chart1_Step7_sub82 : List BankStep := [
  .comb 3771 [(2703,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2695,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3772 [(3759,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3771,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3773 [(3023,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3774 [(3500,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub82 = true := by decide +kernel

def _p_Chart1_Step7_sub83 : List BankStep := [
  .comb 3775 [(2852,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3776 [(3352,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3777 [(3243,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3778 [(3428,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub83 = true := by decide +kernel

def _p_Chart1_Step7_sub84 : List BankStep := [
  .comb 3779 [(3721,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3780 [(3470,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3781 [(3504,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3782 [(3462,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub84 = true := by decide +kernel

def _p_Chart1_Step7_sub85 : List BankStep := [
  .comb 3783 [(2838,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3784 [(2521,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3785 [(2922,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2914,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3786 [(3778,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3785,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub85 = true := by decide +kernel

def _p_Chart1_Step7_sub86 : List BankStep := [
  .comb 3787 [(2839,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3788 [(2774,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3789 [(3218,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3790 [(3025,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub86 = true := by decide +kernel

def _p_Chart1_Step7_sub87 : List BankStep := [
  .comb 3791 [(3774,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3792 [(3694,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])],
  .comb 3793 [(2853,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3794 [(3234,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub87 = true := by decide +kernel

def _p_Chart1_Step7_sub88 : List BankStep := [
  .comb 3795 [(2525,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3796 [(3399,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0])],
  .divGuard 3797 3796 1,
  .comb 3798 [(3353,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub88 = true := by decide +kernel

def _p_Chart1_Step7_sub89 : List BankStep := [
  .comb 3799 [(3479,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3800 [(3431,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3801 [(3273,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3802 [(2923,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(2915,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub89 = true := by decide +kernel

def _p_Chart1_Step7_sub90 : List BankStep := [
  .comb 3803 [(3800,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3802,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0])],
  .comb 3804 [(3515,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3805 [(3452,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3806 [(3036,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub90 = true := by decide +kernel

def _p_Chart1_Step7_sub91 : List BankStep := [
  .comb 3807 [(3230,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3808 [(3489,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3809 [(3498,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3810 [(3051,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub91 = true := by decide +kernel

def _p_Chart1_Step7_sub92 : List BankStep := [
  .comb 3811 [(3426,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3812 [(2727,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3813 [(3350,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3814 [(2619,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub92 = true := by decide +kernel

def _p_Chart1_Step7_sub93 : List BankStep := [
  .comb 3815 [(3749,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])],
  .comb 3816 [(3677,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3114,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3817 [(3811,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3816,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])],
  .comb 3818 [(3125,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub93 = true := by decide +kernel

def _p_Chart1_Step7_sub94 : List BankStep := [
  .comb 3819 [(3789,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3820 [(3279,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3821 [(3480,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 1 1)])],
  .comb 3822 [(3252,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub94 = true := by decide +kernel

def _p_Chart1_Step7_sub95 : List BankStep := [
  .comb 3823 [(3809,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 1 1 2 1 3 1)])],
  .comb 3824 [(3232,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])],
  .comb 3825 [(2841,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3826 [(2858,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub95 = true := by decide +kernel

def _p_Chart1_Step7_sub96 : List BankStep := [
  .comb 3827 [(2738,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 3 1)])],
  .comb 3828 [(3400,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0])],
  .comb 3829 [(3354,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 1 1)])],
  .comb 3830 [(3693,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub96 = true := by decide +kernel

def _p_Chart1_Step7_sub97 : List BankStep := [
  .comb 3831 [(3432,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3115,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 0 1 2 1)])],
  .comb 3832 [(3831,[_p_Chart1_Step7_tN 0 _p_Chart1_Step7_m0]),(3818,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3833 [(3324,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3834 [(3805,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub97 = true := by decide +kernel

def _p_Chart1_Step7_sub98 : List BankStep := [
  .comb 3835 [(3037,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m2 1 1 2 1)])],
  .comb 3836 [(2636,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m2 1 1 3 1)])],
  .comb 3837 [(2564,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0])],
  .divGuard 3838 3837 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub98 = true := by decide +kernel

def _p_Chart1_Step7_sub99 : List BankStep := [
  .comb 3839 [(3193,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m1 0 1)])],
  .comb 3840 [(3466,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 3 1)])],
  .comb 3841 [(3469,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tN 0 (_p_Chart1_Step7_m3 0 1 1 1 2 1)])],
  .comb 3842 [(3502,[_p_Chart1_Step7_tP 1 _p_Chart1_Step7_m0]),(3316,[_p_Chart1_Step7_tP 1 (_p_Chart1_Step7_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step7_sub99 = true := by decide +kernel

def stepChunk7 : List BankStep := _p_Chart1_Step7_sub0 ++ _p_Chart1_Step7_sub1 ++ _p_Chart1_Step7_sub2 ++ _p_Chart1_Step7_sub3 ++ _p_Chart1_Step7_sub4 ++ _p_Chart1_Step7_sub5 ++ _p_Chart1_Step7_sub6 ++ _p_Chart1_Step7_sub7 ++ _p_Chart1_Step7_sub8 ++ _p_Chart1_Step7_sub9 ++ _p_Chart1_Step7_sub10 ++ _p_Chart1_Step7_sub11 ++ _p_Chart1_Step7_sub12 ++ _p_Chart1_Step7_sub13 ++ _p_Chart1_Step7_sub14 ++ _p_Chart1_Step7_sub15 ++ _p_Chart1_Step7_sub16 ++ _p_Chart1_Step7_sub17 ++ _p_Chart1_Step7_sub18 ++ _p_Chart1_Step7_sub19 ++ _p_Chart1_Step7_sub20 ++ _p_Chart1_Step7_sub21 ++ _p_Chart1_Step7_sub22 ++ _p_Chart1_Step7_sub23 ++ _p_Chart1_Step7_sub24 ++ _p_Chart1_Step7_sub25 ++ _p_Chart1_Step7_sub26 ++ _p_Chart1_Step7_sub27 ++ _p_Chart1_Step7_sub28 ++ _p_Chart1_Step7_sub29 ++ _p_Chart1_Step7_sub30 ++ _p_Chart1_Step7_sub31 ++ _p_Chart1_Step7_sub32 ++ _p_Chart1_Step7_sub33 ++ _p_Chart1_Step7_sub34 ++ _p_Chart1_Step7_sub35 ++ _p_Chart1_Step7_sub36 ++ _p_Chart1_Step7_sub37 ++ _p_Chart1_Step7_sub38 ++ _p_Chart1_Step7_sub39 ++ _p_Chart1_Step7_sub40 ++ _p_Chart1_Step7_sub41 ++ _p_Chart1_Step7_sub42 ++ _p_Chart1_Step7_sub43 ++ _p_Chart1_Step7_sub44 ++ _p_Chart1_Step7_sub45 ++ _p_Chart1_Step7_sub46 ++ _p_Chart1_Step7_sub47 ++ _p_Chart1_Step7_sub48 ++ _p_Chart1_Step7_sub49 ++ _p_Chart1_Step7_sub50 ++ _p_Chart1_Step7_sub51 ++ _p_Chart1_Step7_sub52 ++ _p_Chart1_Step7_sub53 ++ _p_Chart1_Step7_sub54 ++ _p_Chart1_Step7_sub55 ++ _p_Chart1_Step7_sub56 ++ _p_Chart1_Step7_sub57 ++ _p_Chart1_Step7_sub58 ++ _p_Chart1_Step7_sub59 ++ _p_Chart1_Step7_sub60 ++ _p_Chart1_Step7_sub61 ++ _p_Chart1_Step7_sub62 ++ _p_Chart1_Step7_sub63 ++ _p_Chart1_Step7_sub64 ++ _p_Chart1_Step7_sub65 ++ _p_Chart1_Step7_sub66 ++ _p_Chart1_Step7_sub67 ++ _p_Chart1_Step7_sub68 ++ _p_Chart1_Step7_sub69 ++ _p_Chart1_Step7_sub70 ++ _p_Chart1_Step7_sub71 ++ _p_Chart1_Step7_sub72 ++ _p_Chart1_Step7_sub73 ++ _p_Chart1_Step7_sub74 ++ _p_Chart1_Step7_sub75 ++ _p_Chart1_Step7_sub76 ++ _p_Chart1_Step7_sub77 ++ _p_Chart1_Step7_sub78 ++ _p_Chart1_Step7_sub79 ++ _p_Chart1_Step7_sub80 ++ _p_Chart1_Step7_sub81 ++ _p_Chart1_Step7_sub82 ++ _p_Chart1_Step7_sub83 ++ _p_Chart1_Step7_sub84 ++ _p_Chart1_Step7_sub85 ++ _p_Chart1_Step7_sub86 ++ _p_Chart1_Step7_sub87 ++ _p_Chart1_Step7_sub88 ++ _p_Chart1_Step7_sub89 ++ _p_Chart1_Step7_sub90 ++ _p_Chart1_Step7_sub91 ++ _p_Chart1_Step7_sub92 ++ _p_Chart1_Step7_sub93 ++ _p_Chart1_Step7_sub94 ++ _p_Chart1_Step7_sub95 ++ _p_Chart1_Step7_sub96 ++ _p_Chart1_Step7_sub97 ++ _p_Chart1_Step7_sub98 ++ _p_Chart1_Step7_sub99

theorem step7_ok : checkStepChunk bank (deg3Guards 1) stepChunk7 = true := by
  unfold stepChunk7 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
