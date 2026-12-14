module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step7_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step7_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step7_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step7_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step7_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step7_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step7_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step7_sub0 : List BankStep := [
  .comb 3404 [(3045,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3405 [(2689,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3406 [(3083,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3407 [(3012,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub0 = true := by decide +kernel

def _p_Chart0_Step7_sub1 : List BankStep := [
  .comb 3408 [(3274,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3409 [(2176,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3410 [(3042,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3411 [(2832,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub1 = true := by decide +kernel

def _p_Chart0_Step7_sub2 : List BankStep := [
  .comb 3412 [(3256,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3413 [(3257,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2167,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3414 [(3407,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3409,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3415 [(3258,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub2 = true := by decide +kernel

def _p_Chart0_Step7_sub3 : List BankStep := [
  .comb 3416 [(3259,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3417 [(2456,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3418 [(2764,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3419 [(2960,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub3 = true := by decide +kernel

def _p_Chart0_Step7_sub4 : List BankStep := [
  .comb 3420 [(2654,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3421 [(3405,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3422 [(3275,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3423 [(2692,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub4 = true := by decide +kernel

def _p_Chart0_Step7_sub5 : List BankStep := [
  .comb 3424 [(3014,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3425 [(2177,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3426 [(3186,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .divGuard 3427 3426 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub5 = true := by decide +kernel

def _p_Chart0_Step7_sub6 : List BankStep := [
  .comb 3428 [(2639,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3429 [(2443,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2168,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3430 [(3424,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3425,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3431 [(2862,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub6 = true := by decide +kernel

def _p_Chart0_Step7_sub7 : List BankStep := [
  .comb 3432 [(3300,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3433 [(3285,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3434 [(3251,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3435 [(3211,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub7 = true := by decide +kernel

def _p_Chart0_Step7_sub8 : List BankStep := [
  .comb 3436 [(3068,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3437 [(2761,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3438 [(2825,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3439 [(3245,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub8 = true := by decide +kernel

def _p_Chart0_Step7_sub9 : List BankStep := [
  .comb 3440 [(3050,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3441 [(2361,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3442 [(3161,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3443 [(3049,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2354,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub9 = true := by decide +kernel

def _p_Chart0_Step7_sub10 : List BankStep := [
  .comb 3444 [(3435,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3441,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .divGuard 3445 3444 2,
  .comb 3446 [(2641,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3447 [(2474,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub10 = true := by decide +kernel

def _p_Chart0_Step7_sub11 : List BankStep := [
  .comb 3448 [(3429,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3449 [(2700,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3450 [(2980,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3451 [(3051,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub11 = true := by decide +kernel

def _p_Chart0_Step7_sub12 : List BankStep := [
  .comb 3452 [(3433,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3453 [(3067,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3454 [(2656,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3455 [(3266,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub12 = true := by decide +kernel

def _p_Chart0_Step7_sub13 : List BankStep := [
  .comb 3456 [(2362,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3457 [(2766,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3458 [(3166,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3459 [(3218,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2355,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub13 = true := by decide +kernel

def _p_Chart0_Step7_sub14 : List BankStep := [
  .comb 3460 [(3459,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3456,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3461 [(3064,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3462 [(3272,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3463 [(3298,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub14 = true := by decide +kernel

def _p_Chart0_Step7_sub15 : List BankStep := [
  .comb 3464 [(3209,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3465 [(2849,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3466 [(2864,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3467 [(3030,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub15 = true := by decide +kernel

def _p_Chart0_Step7_sub16 : List BankStep := [
  .comb 3468 [(3283,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3469 [(2953,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3470 [(3159,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3471 [(2844,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub16 = true := by decide +kernel

def _p_Chart0_Step7_sub17 : List BankStep := [
  .comb 3472 [(2550,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3473 [(3235,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2539,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3474 [(3464,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3472,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3475 [(3446,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub17 = true := by decide +kernel

def _p_Chart0_Step7_sub18 : List BankStep := [
  .comb 3476 [(3220,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3477 [(2668,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3478 [(2670,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3479 [(2702,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub18 = true := by decide +kernel

def _p_Chart0_Step7_sub19 : List BankStep := [
  .comb 3480 [(2962,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3481 [(3169,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3482 [(3468,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3483 [(3060,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub19 = true := by decide +kernel

def _p_Chart0_Step7_sub20 : List BankStep := [
  .comb 3484 [(3071,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3485 [(3428,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3486 [(3267,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3487 [(2551,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub20 = true := by decide +kernel

def _p_Chart0_Step7_sub21 : List BankStep := [
  .comb 3488 [(2983,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2540,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3489 [(3476,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3487,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3490 [(2837,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3491 [(3284,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub21 = true := by decide +kernel

def _p_Chart0_Step7_sub22 : List BankStep := [
  .comb 3492 [(2671,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3493 [(3162,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3494 [(3057,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3495 [(3212,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub22 = true := by decide +kernel

def _p_Chart0_Step7_sub23 : List BankStep := [
  .comb 3496 [(3438,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3497 [(3254,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3498 [(3288,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3499 [(3246,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub23 = true := by decide +kernel

def _p_Chart0_Step7_sub24 : List BankStep := [
  .comb 3500 [(2657,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3501 [(2386,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3502 [(2738,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2730,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3503 [(3495,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3502,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub24 = true := by decide +kernel

def _p_Chart0_Step7_sub25 : List BankStep := [
  .comb 3504 [(2658,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3505 [(2594,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3506 [(3032,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3507 [(2839,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub25 = true := by decide +kernel

def _p_Chart0_Step7_sub26 : List BankStep := [
  .comb 3508 [(3491,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3509 [(3411,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3510 [(2672,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3511 [(3048,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub26 = true := by decide +kernel

def _p_Chart0_Step7_sub27 : List BankStep := [
  .comb 3512 [(2390,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3513 [(3189,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .divGuard 3514 3513 1,
  .comb 3515 [(3163,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub27 = true := by decide +kernel

def _p_Chart0_Step7_sub28 : List BankStep := [
  .comb 3516 [(3263,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3517 [(3215,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3518 [(3087,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3519 [(2739,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2731,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub28 = true := by decide +kernel

def _p_Chart0_Step7_sub29 : List BankStep := [
  .comb 3520 [(3517,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3519,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3521 [(3299,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3522 [(3236,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3523 [(2850,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub29 = true := by decide +kernel

def _p_Chart0_Step7_sub30 : List BankStep := [
  .comb 3524 [(3044,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3525 [(3273,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3526 [(3282,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3527 [(2865,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub30 = true := by decide +kernel

def _p_Chart0_Step7_sub31 : List BankStep := [
  .comb 3528 [(3210,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3529 [(2567,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3530 [(3160,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3531 [(2461,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub31 = true := by decide +kernel

def _p_Chart0_Step7_sub32 : List BankStep := [
  .comb 3532 [(3467,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3533 [(2936,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2927,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3534 [(3528,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3533,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3535 [(2937,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub32 = true := by decide +kernel

def _p_Chart0_Step7_sub33 : List BankStep := [
  .comb 3536 [(3506,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3537 [(3093,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3538 [(3264,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3539 [(3066,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub33 = true := by decide +kernel

def _p_Chart0_Step7_sub34 : List BankStep := [
  .comb 3540 [(3526,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3541 [(3046,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3542 [(2660,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3543 [(2677,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub34 = true := by decide +kernel

def _p_Chart0_Step7_sub35 : List BankStep := [
  .comb 3544 [(2575,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3545 [(3164,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3546 [(3410,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3547 [(3216,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2928,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub35 = true := by decide +kernel

def _p_Chart0_Step7_sub36 : List BankStep := [
  .comb 3548 [(3547,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3535,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3549 [(3141,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3550 [(3522,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3551 [(2851,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub36 = true := by decide +kernel

def _p_Chart0_Step7_sub37 : List BankStep := [
  .comb 3552 [(2478,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3553 [(2411,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .divGuard 3554 3553 1,
  .comb 3555 [(3007,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub37 = true := by decide +kernel

def _p_Chart0_Step7_sub38 : List BankStep := [
  .comb 3556 [(3250,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3557 [(3253,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3558 [(3286,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3559 [(3287,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub38 = true := by decide +kernel

def _p_Chart0_Step7_sub39 : List BankStep := [
  .comb 3560 [(2568,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3561 [(2954,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3562 [(2846,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3563 [(3473,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3132,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub39 = true := by decide +kernel

def _p_Chart0_Step7_sub40 : List BankStep := [
  .comb 3564 [(3555,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3549,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3565 [(2958,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3566 [(3142,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3567 [(2596,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub40 = true := by decide +kernel

def _p_Chart0_Step7_sub41 : List BankStep := [
  .comb 3568 [(3054,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3569 [(3558,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3570 [(3252,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3571 [(3058,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub41 = true := by decide +kernel

def _p_Chart0_Step7_sub42 : List BankStep := [
  .comb 3572 [(2674,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3573 [(3011,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3574 [(3255,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3575 [(3289,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub42 = true := by decide +kernel

def _p_Chart0_Step7_sub43 : List BankStep := [
  .comb 3576 [(3439,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3577 [(3499,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3578 [(2572,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3133,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3579 [(3573,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3566,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub43 = true := by decide +kernel

def _p_Chart0_Step7_sub44 : List BankStep := [
  .comb 3580 [(2642,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3581 [(2643,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3582 [(3036,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3583 [(3241,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub44 = true := by decide +kernel

def _p_Chart0_Step7_sub45 : List BankStep := [
  .comb 3584 [(3293,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3585 [(2552,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3586 [(2742,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3587 [(3465,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub45 = true := by decide +kernel

def _p_Chart0_Step7_sub46 : List BankStep := [
  .comb 3588 [(2733,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3589 [(2743,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3590 [(3483,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3591 [(2559,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub46 = true := by decide +kernel

def _p_Chart0_Step7_sub47 : List BankStep := [
  .comb 3592 [(2547,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3593 [(3492,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3594 [(3510,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2541,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3595 [(3033,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub47 = true := by decide +kernel

def _p_Chart0_Step7_sub48 : List BankStep := [
  .comb 3596 [(2447,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3597 [(2646,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3598 [(3240,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3599 [(3302,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub48 = true := by decide +kernel

def _p_Chart0_Step7_sub49 : List BankStep := [
  .comb 3600 [(2938,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3601 [(3440,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3602 [(3542,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3603 [(2932,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub49 = true := by decide +kernel

def _p_Chart0_Step7_sub50 : List BankStep := [
  .comb 3604 [(2941,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3605 [(2372,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3606 [(2578,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3607 [(3167,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub50 = true := by decide +kernel

def _p_Chart0_Step7_sub51 : List BankStep := [
  .comb 3608 [(3527,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3609 [(3453,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2929,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3610 [(3237,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3611 [(3238,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub51 = true := by decide +kernel

def _p_Chart0_Step7_sub52 : List BankStep := [
  .comb 3612 [(2449,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3613 [(3291,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3614 [(3247,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3615 [(3143,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub52 = true := by decide +kernel

def _p_Chart0_Step7_sub53 : List BankStep := [
  .comb 3616 [(3562,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3617 [(3144,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3618 [(2185,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3619 [(3412,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub53 = true := by decide +kernel

def _p_Chart0_Step7_sub54 : List BankStep := [
  .comb 3620 [(3135,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3621 [(2188,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3622 [(3415,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3623 [(2173,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub54 = true := by decide +kernel

def _p_Chart0_Step7_sub55 : List BankStep := [
  .comb 3624 [(3568,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3625 [(3016,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3134,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3626 [(2827,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3627 [(3596,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub55 = true := by decide +kernel

def _p_Chart0_Step7_sub56 : List BankStep := [
  .comb 3628 [(3612,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3629 [(2450,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3630 [(3084,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3631 [(2178,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub56 = true := by decide +kernel

def _p_Chart0_Step7_sub57 : List BankStep := [
  .comb 3632 [(2364,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3633 [(2843,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3634 [(3443,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3635 [(3307,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub57 = true := by decide +kernel

def _p_Chart0_Step7_sub58 : List BankStep := [
  .comb 3636 [(3413,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3637 [(2812,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3638 [(3120,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2169,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3639 [(3637,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3631,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub58 = true := by decide +kernel

def _p_Chart0_Step7_sub59 : List BankStep := [
  .comb 3640 [(3626,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3641 [(3581,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3642 [(3595,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3643 [(2831,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub59 = true := by decide +kernel

def _p_Chart0_Step7_sub60 : List BankStep := [
  .comb 3644 [(3088,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3645 [(2365,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3646 [(2848,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3647 [(3305,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub60 = true := by decide +kernel

def _p_Chart0_Step7_sub61 : List BankStep := [
  .comb 3648 [(3504,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3649 [(3451,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3650 [(3368,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3651 [(3348,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub61 = true := by decide +kernel

def _p_Chart0_Step7_sub62 : List BankStep := [
  .comb 3652 [(2815,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3653 [(3121,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3654 [(2405,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2356,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3655 [(3652,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3645,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub62 = true := by decide +kernel

def _p_Chart0_Step7_sub63 : List BankStep := [
  .comb 3656 [(3650,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3645,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3657 [(3597,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3658 [(2648,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3659 [(3239,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub63 = true := by decide +kernel

def _p_Chart0_Step7_sub64 : List BankStep := [
  .comb 3660 [(3301,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3661 [(3097,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3662 [(2367,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3663 [(3260,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub64 = true := by decide +kernel

def _p_Chart0_Step7_sub65 : List BankStep := [
  .comb 3664 [(3377,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3665 [(3217,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3666 [(3638,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3667 [(3466,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub65 = true := by decide +kernel

def _p_Chart0_Step7_sub66 : List BankStep := [
  .comb 3668 [(3436,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2357,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3669 [(3665,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3662,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3670 [(3580,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3671 [(3034,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub66 = true := by decide +kernel

def _p_Chart0_Step7_sub67 : List BankStep := [
  .comb 3672 [(3610,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3673 [(2647,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3674 [(3085,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3675 [(2182,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub67 = true := by decide +kernel

def _p_Chart0_Step7_sub68 : List BankStep := [
  .comb 3676 [(3471,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3677 [(2553,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3678 [(2542,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3679 [(3306,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub68 = true := by decide +kernel

def _p_Chart0_Step7_sub69 : List BankStep := [
  .comb 3680 [(3052,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3681 [(3013,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3682 [(3666,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3683 [(3408,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2171,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub69 = true := by decide +kernel

def _p_Chart0_Step7_sub70 : List BankStep := [
  .comb 3684 [(3681,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3675,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3685 [(3671,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3686 [(3657,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3687 [(3582,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub70 = true := by decide +kernel

def _p_Chart0_Step7_sub71 : List BankStep := [
  .comb 3688 [(3039,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3689 [(3096,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3690 [(2554,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3691 [(3304,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub71 = true := by decide +kernel

def _p_Chart0_Step7_sub72 : List BankStep := [
  .comb 3692 [(2931,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3693 [(3056,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3694 [(3018,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3695 [(3327,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub72 = true := by decide +kernel

def _p_Chart0_Step7_sub73 : List BankStep := [
  .comb 3696 [(3388,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3697 [(3543,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3698 [(3484,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3699 [(2592,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2543,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub73 = true := by decide +kernel

def _p_Chart0_Step7_sub74 : List BankStep := [
  .comb 3700 [(3694,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3690,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3701 [(3672,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3702 [(3659,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3703 [(3583,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub74 = true := by decide +kernel

def _p_Chart0_Step7_sub75 : List BankStep := [
  .comb 3704 [(3242,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3705 [(3294,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3706 [(3101,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3707 [(2557,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub75 = true := by decide +kernel

def _p_Chart0_Step7_sub76 : List BankStep := [
  .comb 3708 [(3262,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3709 [(3486,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3710 [(3695,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3711 [(3221,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub76 = true := by decide +kernel

def _p_Chart0_Step7_sub77 : List BankStep := [
  .comb 3712 [(3360,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3713 [(3572,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2545,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3714 [(3711,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3707,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3715 [(3642,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub77 = true := by decide +kernel

def _p_Chart0_Step7_sub78 : List BankStep := [
  .comb 3716 [(3687,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3717 [(3037,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3718 [(3244,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3719 [(3295,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub78 = true := by decide +kernel

def _p_Chart0_Step7_sub79 : List BankStep := [
  .comb 3720 [(2705,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3721 [(3523,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3722 [(3494,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3723 [(3269,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub79 = true := by decide +kernel

def _p_Chart0_Step7_sub80 : List BankStep := [
  .comb 3724 [(2744,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3725 [(3328,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3726 [(2943,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3727 [(3224,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2734,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub80 = true := by decide +kernel

def _p_Chart0_Step7_sub81 : List BankStep := [
  .comb 3728 [(3727,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3724,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3729 [(3611,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3730 [(3598,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3731 [(3243,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub81 = true := by decide +kernel

def _p_Chart0_Step7_sub82 : List BankStep := [
  .comb 3732 [(3718,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3733 [(3297,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3734 [(2708,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3735 [(3571,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub82 = true := by decide +kernel

def _p_Chart0_Step7_sub83 : List BankStep := [
  .comb 3736 [(3538,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3737 [(3271,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3738 [(3710,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3739 [(2944,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub83 = true := by decide +kernel

def _p_Chart0_Step7_sub84 : List BankStep := [
  .comb 3740 [(3149,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3741 [(3226,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3742 [(3390,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2933,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3743 [(3741,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3739,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub84 = true := by decide +kernel

def _p_Chart0_Step7_sub85 : List BankStep := [
  .comb 3744 [(3742,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(3739,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3745 [(3640,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3746 [(3670,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3747 [(3290,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub85 = true := by decide +kernel

def _p_Chart0_Step7_sub86 : List BankStep := [
  .comb 3748 [(3509,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])],
  .comb 3749 [(3614,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3750 [(2835,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3751 [(2181,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub86 = true := by decide +kernel

def _p_Chart0_Step7_sub87 : List BankStep := [
  .comb 3752 [(2741,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3753 [(2732,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .divGuard 3754 3753 2,
  .comb 3755 [(2845,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub87 = true := by decide +kernel

def _p_Chart0_Step7_sub88 : List BankStep := [
  .comb 3756 [(3500,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3757 [(3308,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3758 [(3416,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3759 [(2813,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub88 = true := by decide +kernel

def _p_Chart0_Step7_sub89 : List BankStep := [
  .comb 3760 [(3725,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3761 [(2777,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2170,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0])],
  .comb 3762 [(3759,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3751,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3763 [(3685,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub89 = true := by decide +kernel

def _p_Chart0_Step7_sub90 : List BankStep := [
  .comb 3764 [(3627,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 1 1 3 1)])],
  .comb 3765 [(3729,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 1 1)])],
  .comb 3766 [(2693,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3767 [(3546,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub90 = true := by decide +kernel

def _p_Chart0_Step7_sub91 : List BankStep := [
  .comb 3768 [(3043,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 1 1)])],
  .comb 3769 [(2184,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3770 [(3531,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3771 [(3303,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub91 = true := by decide +kernel

def _p_Chart0_Step7_sub92 : List BankStep := [
  .comb 3772 [(2940,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 0 1)])],
  .comb 3773 [(2930,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3774 [(3053,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3775 [(3015,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub92 = true := by decide +kernel

def _p_Chart0_Step7_sub93 : List BankStep := [
  .comb 3776 [(3760,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3777 [(3422,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2172,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3778 [(3775,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3769,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])],
  .comb 3779 [(3628,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub93 = true := by decide +kernel

def _p_Chart0_Step7_sub94 : List BankStep := [
  .comb 3780 [(3702,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3781 [(3730,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3782 [(3292,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3783 [(3576,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub94 = true := by decide +kernel

def _p_Chart0_Step7_sub95 : List BankStep := [
  .comb 3784 [(3248,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3785 [(3098,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3786 [(2370,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3787 [(3261,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub95 = true := by decide +kernel

def _p_Chart0_Step7_sub96 : List BankStep := [
  .comb 3788 [(3455,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 1 1 2 1)])],
  .comb 3789 [(3369,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3790 [(3219,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])],
  .comb 3791 [(3359,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub96 = true := by decide +kernel

def _p_Chart0_Step7_sub97 : List BankStep := [
  .comb 3792 [(3653,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 1 1 2 1)])],
  .comb 3793 [(3552,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(2358,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])],
  .comb 3794 [(3790,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3786,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 2 1)])],
  .comb 3795 [(3789,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0]),(3786,[_p_Chart0_Step7_tP 1 _p_Chart0_Step7_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub97 = true := by decide +kernel

def _p_Chart0_Step7_sub98 : List BankStep := [
  .comb 3796 [(3703,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 3 1)])],
  .comb 3797 [(3732,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m2 0 1 2 1)])],
  .comb 3798 [(3577,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m3 0 1 2 1 3 1)])],
  .comb 3799 [(3749,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub98 = true := by decide +kernel

def _p_Chart0_Step7_sub99 : List BankStep := [
  .comb 3800 [(3296,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m4 0 1 1 1 2 1 3 1)])],
  .comb 3801 [(3249,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3802 [(2707,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tN 0 (_p_Chart0_Step7_m1 3 1)])],
  .comb 3803 [(3551,[_p_Chart0_Step7_tN 0 _p_Chart0_Step7_m0]),(2735,[_p_Chart0_Step7_tP 1 (_p_Chart0_Step7_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step7_sub99 = true := by decide +kernel

def stepChunk7 : List BankStep := _p_Chart0_Step7_sub0 ++ _p_Chart0_Step7_sub1 ++ _p_Chart0_Step7_sub2 ++ _p_Chart0_Step7_sub3 ++ _p_Chart0_Step7_sub4 ++ _p_Chart0_Step7_sub5 ++ _p_Chart0_Step7_sub6 ++ _p_Chart0_Step7_sub7 ++ _p_Chart0_Step7_sub8 ++ _p_Chart0_Step7_sub9 ++ _p_Chart0_Step7_sub10 ++ _p_Chart0_Step7_sub11 ++ _p_Chart0_Step7_sub12 ++ _p_Chart0_Step7_sub13 ++ _p_Chart0_Step7_sub14 ++ _p_Chart0_Step7_sub15 ++ _p_Chart0_Step7_sub16 ++ _p_Chart0_Step7_sub17 ++ _p_Chart0_Step7_sub18 ++ _p_Chart0_Step7_sub19 ++ _p_Chart0_Step7_sub20 ++ _p_Chart0_Step7_sub21 ++ _p_Chart0_Step7_sub22 ++ _p_Chart0_Step7_sub23 ++ _p_Chart0_Step7_sub24 ++ _p_Chart0_Step7_sub25 ++ _p_Chart0_Step7_sub26 ++ _p_Chart0_Step7_sub27 ++ _p_Chart0_Step7_sub28 ++ _p_Chart0_Step7_sub29 ++ _p_Chart0_Step7_sub30 ++ _p_Chart0_Step7_sub31 ++ _p_Chart0_Step7_sub32 ++ _p_Chart0_Step7_sub33 ++ _p_Chart0_Step7_sub34 ++ _p_Chart0_Step7_sub35 ++ _p_Chart0_Step7_sub36 ++ _p_Chart0_Step7_sub37 ++ _p_Chart0_Step7_sub38 ++ _p_Chart0_Step7_sub39 ++ _p_Chart0_Step7_sub40 ++ _p_Chart0_Step7_sub41 ++ _p_Chart0_Step7_sub42 ++ _p_Chart0_Step7_sub43 ++ _p_Chart0_Step7_sub44 ++ _p_Chart0_Step7_sub45 ++ _p_Chart0_Step7_sub46 ++ _p_Chart0_Step7_sub47 ++ _p_Chart0_Step7_sub48 ++ _p_Chart0_Step7_sub49 ++ _p_Chart0_Step7_sub50 ++ _p_Chart0_Step7_sub51 ++ _p_Chart0_Step7_sub52 ++ _p_Chart0_Step7_sub53 ++ _p_Chart0_Step7_sub54 ++ _p_Chart0_Step7_sub55 ++ _p_Chart0_Step7_sub56 ++ _p_Chart0_Step7_sub57 ++ _p_Chart0_Step7_sub58 ++ _p_Chart0_Step7_sub59 ++ _p_Chart0_Step7_sub60 ++ _p_Chart0_Step7_sub61 ++ _p_Chart0_Step7_sub62 ++ _p_Chart0_Step7_sub63 ++ _p_Chart0_Step7_sub64 ++ _p_Chart0_Step7_sub65 ++ _p_Chart0_Step7_sub66 ++ _p_Chart0_Step7_sub67 ++ _p_Chart0_Step7_sub68 ++ _p_Chart0_Step7_sub69 ++ _p_Chart0_Step7_sub70 ++ _p_Chart0_Step7_sub71 ++ _p_Chart0_Step7_sub72 ++ _p_Chart0_Step7_sub73 ++ _p_Chart0_Step7_sub74 ++ _p_Chart0_Step7_sub75 ++ _p_Chart0_Step7_sub76 ++ _p_Chart0_Step7_sub77 ++ _p_Chart0_Step7_sub78 ++ _p_Chart0_Step7_sub79 ++ _p_Chart0_Step7_sub80 ++ _p_Chart0_Step7_sub81 ++ _p_Chart0_Step7_sub82 ++ _p_Chart0_Step7_sub83 ++ _p_Chart0_Step7_sub84 ++ _p_Chart0_Step7_sub85 ++ _p_Chart0_Step7_sub86 ++ _p_Chart0_Step7_sub87 ++ _p_Chart0_Step7_sub88 ++ _p_Chart0_Step7_sub89 ++ _p_Chart0_Step7_sub90 ++ _p_Chart0_Step7_sub91 ++ _p_Chart0_Step7_sub92 ++ _p_Chart0_Step7_sub93 ++ _p_Chart0_Step7_sub94 ++ _p_Chart0_Step7_sub95 ++ _p_Chart0_Step7_sub96 ++ _p_Chart0_Step7_sub97 ++ _p_Chart0_Step7_sub98 ++ _p_Chart0_Step7_sub99

theorem step7_ok : checkStepChunk bank (deg3Guards 0) stepChunk7 = true := by
  unfold stepChunk7 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
