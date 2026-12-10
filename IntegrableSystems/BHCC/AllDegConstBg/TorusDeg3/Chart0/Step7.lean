import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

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
  .comb 3404 [(3045,[tN 0 m0]),(2167,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3405 [(2689,[tN 0 m0]),(2167,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3406 [(3083,[tN 0 m0]),(2167,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3407 [(3012,[tN 0 m0]),(2167,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 3408 [(3274,[tN 0 m0]),(2167,[tP 1 (m2 0 1 3 1)])],
  .comb 3409 [(2176,[tN 0 m0]),(2167,[tN 0 (m1 2 1)])],
  .comb 3410 [(3042,[tN 0 m0]),(2167,[tN 0 (m2 0 1 2 1)])],
  .comb 3411 [(2832,[tN 0 m0]),(2167,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 3412 [(3256,[tN 0 m0]),(2167,[tN 0 (m2 0 1 1 1)])],
  .comb 3413 [(3257,[tN 0 m0]),(2167,[tN 0 (m2 1 1 3 1)])],
  .comb 3414 [(3407,[tP 1 m0]),(3409,[tP 1 m0])],
  .comb 3415 [(3258,[tP 1 m0]),(2168,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 3416 [(3259,[tP 1 m0]),(2168,[tP 1 (m2 1 1 2 1)])],
  .comb 3417 [(2456,[tP 1 m0]),(2168,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3418 [(2764,[tP 1 m0]),(2168,[tP 1 (m1 1 1)])],
  .comb 3419 [(2960,[tP 1 m0]),(2168,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 3420 [(2654,[tP 1 m0]),(2168,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3421 [(3405,[tP 1 m0]),(2168,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3422 [(3275,[tP 1 m0]),(2168,[tN 0 (m2 0 1 2 1)])],
  .comb 3423 [(2692,[tP 1 m0]),(2168,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 3424 [(3014,[tP 1 m0]),(2168,[tP 1 (m1 3 1)])],
  .comb 3425 [(2177,[tP 1 m0]),(2168,[tN 0 (m1 3 1)])],
  .comb 3426 [(3186,[tP 1 m0]),(2168,[tP 1 m0])],
  .divGuard 3427 3426 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 3428 [(2639,[tP 1 m0]),(2168,[tP 1 (m2 0 1 3 1)])],
  .comb 3429 [(2443,[tP 1 m0]),(2168,[tN 0 (m2 1 1 3 1)])],
  .comb 3430 [(3424,[tN 0 m0]),(3425,[tN 0 m0])],
  .comb 3431 [(2862,[tN 0 m0]),(2354,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 3432 [(3300,[tN 0 m0]),(2354,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3433 [(3285,[tN 0 m0]),(2354,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3434 [(3251,[tN 0 m0]),(2354,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3435 [(3211,[tN 0 m0]),(2354,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 3436 [(3068,[tN 0 m0]),(2354,[tN 0 (m2 0 1 3 1)])],
  .comb 3437 [(2761,[tN 0 m0]),(2354,[tP 1 (m1 2 1)])],
  .comb 3438 [(2825,[tN 0 m0]),(2354,[tP 1 (m2 1 1 2 1)])],
  .comb 3439 [(3245,[tN 0 m0]),(2354,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 3440 [(3050,[tN 0 m0]),(2354,[tP 1 (m2 0 1 2 1)])],
  .comb 3441 [(2361,[tN 0 m0]),(2354,[tP 1 (m1 1 1)])],
  .comb 3442 [(3161,[tN 0 m0]),(2354,[tP 1 (m1 0 1)])],
  .comb 3443 [(3049,[tN 0 m0]),(2354,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 3444 [(3435,[tN 0 m0]),(3441,[tP 1 (m1 3 1)])],
  .divGuard 3445 3444 2,
  .comb 3446 [(2641,[tN 0 m0]),(2355,[tN 0 (m2 0 1 3 1)])],
  .comb 3447 [(2474,[tN 0 m0]),(2355,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 3448 [(3429,[tN 0 m0]),(2355,[tN 0 (m2 2 1 3 1)])],
  .comb 3449 [(2700,[tN 0 m0]),(2355,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3450 [(2980,[tN 0 m0]),(2355,[tN 0 m0])],
  .comb 3451 [(3051,[tN 0 m0]),(2355,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 3452 [(3433,[tN 0 m0]),(2355,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3453 [(3067,[tN 0 m0]),(2355,[tN 0 (m2 0 1 2 1)])],
  .comb 3454 [(2656,[tN 0 m0]),(2355,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3455 [(3266,[tN 0 m0]),(2355,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 3456 [(2362,[tN 0 m0]),(2355,[tP 1 (m1 3 1)])],
  .comb 3457 [(2766,[tN 0 m0]),(2355,[tP 1 (m1 2 1)])],
  .comb 3458 [(3166,[tN 0 m0]),(2355,[tP 1 (m1 0 1)])],
  .comb 3459 [(3218,[tN 0 m0]),(2355,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 3460 [(3459,[tN 0 m0]),(3456,[tP 1 (m1 2 1)])],
  .comb 3461 [(3064,[tN 0 m0]),(2539,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3462 [(3272,[tN 0 m0]),(2539,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3463 [(3298,[tN 0 m0]),(2539,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 3464 [(3209,[tN 0 m0]),(2539,[tN 0 (m2 0 1 3 1)])],
  .comb 3465 [(2849,[tN 0 m0]),(2539,[tP 1 (m2 1 1 2 1)])],
  .comb 3466 [(2864,[tN 0 m0]),(2539,[tN 0 (m2 1 1 3 1)])],
  .comb 3467 [(3030,[tN 0 m0]),(2539,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 3468 [(3283,[tN 0 m0]),(2539,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3469 [(2953,[tN 0 m0]),(2539,[tN 0 (m1 2 1)])],
  .comb 3470 [(3159,[tN 0 m0]),(2539,[tN 0 (m1 1 1)])],
  .comb 3471 [(2844,[tN 0 m0]),(2539,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 3472 [(2550,[tN 0 m0]),(2539,[tP 1 (m1 0 1)])],
  .comb 3473 [(3235,[tN 0 m0]),(2539,[tN 0 (m2 0 1 1 1)])],
  .comb 3474 [(3464,[tN 0 m0]),(3472,[tN 0 (m1 3 1)])],
  .comb 3475 [(3446,[tP 1 m0]),(2540,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 3476 [(3220,[tP 1 m0]),(2540,[tN 0 (m2 0 1 3 1)])],
  .comb 3477 [(2668,[tP 1 m0]),(2540,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3478 [(2670,[tP 1 m0]),(2540,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3479 [(2702,[tP 1 m0]),(2540,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 3480 [(2962,[tP 1 m0]),(2540,[tP 1 (m1 2 1)])],
  .comb 3481 [(3169,[tP 1 m0]),(2540,[tN 0 (m1 1 1)])],
  .comb 3482 [(3468,[tP 1 m0]),(2540,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3483 [(3060,[tP 1 m0]),(2540,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 3484 [(3071,[tP 1 m0]),(2540,[tN 0 (m2 0 1 2 1)])],
  .comb 3485 [(3428,[tP 1 m0]),(2540,[tP 1 (m2 2 1 3 1)])],
  .comb 3486 [(3267,[tP 1 m0]),(2540,[tN 0 (m2 0 1 1 1)])],
  .comb 3487 [(2551,[tP 1 m0]),(2540,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 3488 [(2983,[tP 1 m0]),(2540,[tN 0 m0])],
  .comb 3489 [(3476,[tN 0 m0]),(3487,[tP 1 (m1 0 1)])],
  .comb 3490 [(2837,[tP 1 m0]),(2730,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3491 [(3284,[tP 1 m0]),(2730,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 3492 [(2671,[tP 1 m0]),(2730,[tP 1 (m2 0 1 3 1)])],
  .comb 3493 [(3162,[tP 1 m0]),(2730,[tP 1 (m1 0 1)])],
  .comb 3494 [(3057,[tP 1 m0]),(2730,[tN 0 (m2 0 1 2 1)])],
  .comb 3495 [(3212,[tP 1 m0]),(2730,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 3496 [(3438,[tP 1 m0]),(2730,[tN 0 (m2 1 1 3 1)])],
  .comb 3497 [(3254,[tP 1 m0]),(2730,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3498 [(3288,[tP 1 m0]),(2730,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3499 [(3246,[tP 1 m0]),(2730,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 3500 [(2657,[tP 1 m0]),(2730,[tP 1 (m2 2 1 3 1)])],
  .comb 3501 [(2386,[tP 1 m0]),(2730,[tP 1 (m1 3 1)])],
  .comb 3502 [(2738,[tP 1 m0]),(2730,[tP 1 (m1 1 1)])],
  .comb 3503 [(3495,[tP 1 m0]),(3502,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 3504 [(2658,[tP 1 m0]),(2731,[tN 0 (m2 1 1 3 1)])],
  .comb 3505 [(2594,[tP 1 m0]),(2731,[tN 0 (m1 1 1)])],
  .comb 3506 [(3032,[tP 1 m0]),(2731,[tP 1 (m2 0 1 2 1)])],
  .comb 3507 [(2839,[tP 1 m0]),(2731,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 3508 [(3491,[tP 1 m0]),(2731,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3509 [(3411,[tP 1 m0]),(2731,[tP 1 (m2 2 1 3 1)])],
  .comb 3510 [(2672,[tP 1 m0]),(2731,[tN 0 (m2 0 1 3 1)])],
  .comb 3511 [(3048,[tP 1 m0]),(2731,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 3512 [(2390,[tP 1 m0]),(2731,[tP 1 (m1 3 1)])],
  .comb 3513 [(3189,[tP 1 m0]),(2731,[tP 1 m0])],
  .divGuard 3514 3513 1,
  .comb 3515 [(3163,[tP 1 m0]),(2731,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 3516 [(3263,[tP 1 m0]),(2731,[tP 1 (m2 0 1 1 1)])],
  .comb 3517 [(3215,[tP 1 m0]),(2731,[tP 1 (m1 2 1)])],
  .comb 3518 [(3087,[tP 1 m0]),(2731,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3519 [(2739,[tP 1 m0]),(2731,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 3520 [(3517,[tP 1 m0]),(3519,[tN 0 m0])],
  .comb 3521 [(3299,[tN 0 m0]),(2927,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3522 [(3236,[tN 0 m0]),(2927,[tN 0 (m2 0 1 1 1)])],
  .comb 3523 [(2850,[tN 0 m0]),(2927,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 3524 [(3044,[tN 0 m0]),(2927,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3525 [(3273,[tN 0 m0]),(2927,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3526 [(3282,[tN 0 m0]),(2927,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3527 [(2865,[tN 0 m0]),(2927,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 3528 [(3210,[tN 0 m0]),(2927,[tP 1 (m2 0 1 2 1)])],
  .comb 3529 [(2567,[tN 0 m0]),(2927,[tP 1 (m1 3 1)])],
  .comb 3530 [(3160,[tN 0 m0]),(2927,[tN 0 (m1 1 1)])],
  .comb 3531 [(2461,[tN 0 m0]),(2927,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 3532 [(3467,[tN 0 m0]),(2927,[tP 1 (m2 0 1 3 1)])],
  .comb 3533 [(2936,[tN 0 m0]),(2927,[tN 0 (m1 0 1)])],
  .comb 3534 [(3528,[tP 1 m0]),(3533,[tP 1 (m1 2 1)])],
  .comb 3535 [(2937,[tN 0 m0]),(2928,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 3536 [(3506,[tN 0 m0]),(2928,[tP 1 (m2 1 1 2 1)])],
  .comb 3537 [(3093,[tN 0 m0]),(2928,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3538 [(3264,[tN 0 m0]),(2928,[tP 1 (m2 0 1 1 1)])],
  .comb 3539 [(3066,[tN 0 m0]),(2928,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 3540 [(3526,[tN 0 m0]),(2928,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3541 [(3046,[tN 0 m0]),(2928,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3542 [(2660,[tN 0 m0]),(2928,[tP 1 (m2 1 1 3 1)])],
  .comb 3543 [(2677,[tN 0 m0]),(2928,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 3544 [(2575,[tN 0 m0]),(2928,[tP 1 (m1 3 1)])],
  .comb 3545 [(3164,[tN 0 m0]),(2928,[tN 0 (m1 1 1)])],
  .comb 3546 [(3410,[tN 0 m0]),(2928,[tP 1 (m2 2 1 3 1)])],
  .comb 3547 [(3216,[tN 0 m0]),(2928,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 3548 [(3547,[tN 0 m0]),(3535,[tN 0 (m1 0 1)])],
  .comb 3549 [(3141,[tP 1 m0]),(3132,[tP 1 (m1 0 1)])],
  .comb 3550 [(3522,[tP 1 m0]),(3132,[tP 1 (m2 0 1 2 1)])],
  .comb 3551 [(2851,[tP 1 m0]),(3132,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 3552 [(2478,[tP 1 m0]),(3132,[tN 0 (m2 1 1 3 1)])],
  .comb 3553 [(2411,[tP 1 m0]),(3132,[tP 1 m0])],
  .divGuard 3554 3553 1,
  .comb 3555 [(3007,[tP 1 m0]),(3132,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 3556 [(3250,[tP 1 m0]),(3132,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3557 [(3253,[tP 1 m0]),(3132,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3558 [(3286,[tP 1 m0]),(3132,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3559 [(3287,[tP 1 m0]),(3132,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 3560 [(2568,[tP 1 m0]),(3132,[tN 0 (m1 3 1)])],
  .comb 3561 [(2954,[tP 1 m0]),(3132,[tN 0 (m1 2 1)])],
  .comb 3562 [(2846,[tP 1 m0]),(3132,[tN 0 (m2 2 1 3 1)])],
  .comb 3563 [(3473,[tP 1 m0]),(3132,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 3564 [(3555,[tP 1 m0]),(3549,[tN 0 m0])],
  .comb 3565 [(2958,[tN 0 m0]),(3133,[tN 0 (m1 2 1)])],
  .comb 3566 [(3142,[tN 0 m0]),(3133,[tN 0 (m1 1 1)])],
  .comb 3567 [(2596,[tN 0 m0]),(3133,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 3568 [(3054,[tN 0 m0]),(3133,[tN 0 (m2 2 1 3 1)])],
  .comb 3569 [(3558,[tN 0 m0]),(3133,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3570 [(3252,[tN 0 m0]),(3133,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3571 [(3058,[tN 0 m0]),(3133,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 3572 [(2674,[tN 0 m0]),(3133,[tP 1 (m2 0 1 3 1)])],
  .comb 3573 [(3011,[tN 0 m0]),(3133,[tP 1 (m1 0 1)])],
  .comb 3574 [(3255,[tN 0 m0]),(3133,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3575 [(3289,[tN 0 m0]),(3133,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 3576 [(3439,[tN 0 m0]),(3133,[tP 1 (m2 1 1 3 1)])],
  .comb 3577 [(3499,[tN 0 m0]),(3133,[tP 1 (m2 1 1 2 1)])],
  .comb 3578 [(2572,[tN 0 m0]),(3133,[tP 1 (m1 3 1)])],
  .comb 3579 [(3573,[tP 1 m0]),(3566,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 3580 [(2642,[tP 1 m0]),(2541,[tP 1 (m2 2 1 3 1)])],
  .comb 3581 [(2643,[tP 1 m0]),(2541,[tN 0 (m2 1 1 3 1)])],
  .comb 3582 [(3036,[tP 1 m0]),(2541,[tN 0 (m2 0 1 2 1)])],
  .comb 3583 [(3241,[tP 1 m0]),(2541,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 3584 [(3293,[tP 1 m0]),(2541,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3585 [(2552,[tP 1 m0]),(2541,[tP 1 (m1 3 1)])],
  .comb 3586 [(2742,[tP 1 m0]),(2541,[tP 1 (m1 2 1)])],
  .comb 3587 [(3465,[tP 1 m0]),(2541,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 3588 [(2733,[tP 1 m0]),(2541,[tN 0 m0])],
  .comb 3589 [(2743,[tP 1 m0]),(2541,[tP 1 (m1 1 1)])],
  .comb 3590 [(3483,[tP 1 m0]),(2541,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3591 [(2559,[tP 1 m0]),(2541,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 3592 [(2547,[tP 1 m0]),(2541,[tP 1 m0])],
  .comb 3593 [(3492,[tP 1 m0]),(2541,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3594 [(3510,[tP 1 m0]),(2541,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3595 [(3033,[tP 1 m0]),(2929,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 3596 [(2447,[tP 1 m0]),(2929,[tP 1 (m2 2 1 3 1)])],
  .comb 3597 [(2646,[tP 1 m0]),(2929,[tP 1 (m2 0 1 3 1)])],
  .comb 3598 [(3240,[tP 1 m0]),(2929,[tP 1 (m2 0 1 1 1)])],
  .comb 3599 [(3302,[tP 1 m0]),(2929,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 3600 [(2938,[tP 1 m0]),(2929,[tN 0 (m1 2 1)])],
  .comb 3601 [(3440,[tP 1 m0]),(2929,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3602 [(3542,[tP 1 m0]),(2929,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3603 [(2932,[tP 1 m0]),(2929,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 3604 [(2941,[tP 1 m0]),(2929,[tP 1 (m1 0 1)])],
  .comb 3605 [(2372,[tP 1 m0]),(2929,[tN 0 (m1 1 1)])],
  .comb 3606 [(2578,[tP 1 m0]),(2929,[tN 0 (m1 3 1)])],
  .comb 3607 [(3167,[tP 1 m0]),(2929,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 3608 [(3527,[tP 1 m0]),(2929,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3609 [(3453,[tP 1 m0]),(2929,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3610 [(3237,[tN 0 m0]),(3134,[tN 0 (m2 0 1 3 1)])],
  .comb 3611 [(3238,[tN 0 m0]),(3134,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 3612 [(2449,[tN 0 m0]),(3134,[tN 0 (m2 1 1 3 1)])],
  .comb 3613 [(3291,[tN 0 m0]),(3134,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3614 [(3247,[tN 0 m0]),(3134,[tN 0 (m2 1 1 2 1)])],
  .comb 3615 [(3143,[tN 0 m0]),(3134,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 3616 [(3562,[tN 0 m0]),(3134,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3617 [(3144,[tN 0 m0]),(3134,[tN 0 (m1 0 1)])],
  .comb 3618 [(2185,[tN 0 m0]),(3134,[tN 0 (m1 3 1)])],
  .comb 3619 [(3412,[tN 0 m0]),(3134,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 3620 [(3135,[tN 0 m0]),(3134,[tN 0 m0])],
  .comb 3621 [(2188,[tN 0 m0]),(3134,[tP 1 (m1 2 1)])],
  .comb 3622 [(3415,[tN 0 m0]),(3134,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3623 [(2173,[tN 0 m0]),(3134,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 3624 [(3568,[tN 0 m0]),(3134,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3625 [(3016,[tN 0 m0]),(3134,[tN 0 (m1 3 1)])],
  .comb 3626 [(2827,[tN 0 m0]),(2169,[tP 1 (m2 1 1 2 1)])],
  .comb 3627 [(3596,[tN 0 m0]),(2169,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 3628 [(3612,[tN 0 m0]),(2169,[tP 1 (m2 0 1 1 1)])],
  .comb 3629 [(2450,[tN 0 m0]),(2169,[tP 1 (m1 0 1)])],
  .comb 3630 [(3084,[tN 0 m0]),(2169,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3631 [(2178,[tN 0 m0]),(2169,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 3632 [(2364,[tN 0 m0]),(2169,[tN 0 (m1 1 1)])],
  .comb 3633 [(2843,[tN 0 m0]),(2169,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3634 [(3443,[tN 0 m0]),(2169,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3635 [(3307,[tN 0 m0]),(2169,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 3636 [(3413,[tN 0 m0]),(2169,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3637 [(2812,[tN 0 m0]),(2169,[tP 1 (m1 3 1)])],
  .comb 3638 [(3120,[tN 0 m0]),(2169,[tN 0 (m2 0 1 3 1)])],
  .comb 3639 [(3637,[tN 0 m0]),(3631,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 3640 [(3626,[tN 0 m0]),(2356,[tN 0 (m2 2 1 3 1)])],
  .comb 3641 [(3581,[tN 0 m0]),(2356,[tN 0 (m2 0 1 3 1)])],
  .comb 3642 [(3595,[tN 0 m0]),(2356,[tP 1 (m2 0 1 2 1)])],
  .comb 3643 [(2831,[tN 0 m0]),(2356,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 3644 [(3088,[tN 0 m0]),(2356,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3645 [(2365,[tN 0 m0]),(2356,[tN 0 (m1 3 1)])],
  .comb 3646 [(2848,[tN 0 m0]),(2356,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3647 [(3305,[tN 0 m0]),(2356,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 3648 [(3504,[tN 0 m0]),(2356,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3649 [(3451,[tN 0 m0]),(2356,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3650 [(3368,[tN 0 m0]),(2356,[tN 0 (m1 3 1)])],
  .comb 3651 [(3348,[tN 0 m0]),(2356,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 3652 [(2815,[tN 0 m0]),(2356,[tN 0 (m2 1 1 3 1)])],
  .comb 3653 [(3121,[tN 0 m0]),(2356,[tN 0 (m2 0 1 1 1)])],
  .comb 3654 [(2405,[tN 0 m0]),(2356,[tN 0 m0])],
  .comb 3655 [(3652,[tP 1 m0]),(3645,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 3656 [(3650,[tP 1 m0]),(3645,[tN 0 m0])],
  .comb 3657 [(3597,[tP 1 m0]),(2357,[tP 1 (m2 0 1 2 1)])],
  .comb 3658 [(2648,[tP 1 m0]),(2357,[tP 1 (m1 2 1)])],
  .comb 3659 [(3239,[tP 1 m0]),(2357,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 3660 [(3301,[tP 1 m0]),(2357,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3661 [(3097,[tP 1 m0]),(2357,[tN 0 (m1 2 1)])],
  .comb 3662 [(2367,[tP 1 m0]),(2357,[tP 1 (m1 1 1)])],
  .comb 3663 [(3260,[tP 1 m0]),(2357,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 3664 [(3377,[tP 1 m0]),(2357,[tN 0 (m1 0 1)])],
  .comb 3665 [(3217,[tP 1 m0]),(2357,[tP 1 (m2 2 1 3 1)])],
  .comb 3666 [(3638,[tP 1 m0]),(2357,[tP 1 (m2 2 1 3 1)])],
  .comb 3667 [(3466,[tP 1 m0]),(2357,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 3668 [(3436,[tP 1 m0]),(2357,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3669 [(3665,[tP 1 m0]),(3662,[tN 0 (m1 3 1)])],
  .comb 3670 [(3580,[tN 0 m0]),(2171,[tP 1 (m2 1 1 2 1)])],
  .comb 3671 [(3034,[tN 0 m0]),(2171,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 3672 [(3610,[tN 0 m0]),(2171,[tP 1 (m2 0 1 1 1)])],
  .comb 3673 [(2647,[tN 0 m0]),(2171,[tN 0 (m1 1 1)])],
  .comb 3674 [(3085,[tN 0 m0]),(2171,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3675 [(2182,[tN 0 m0]),(2171,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 3676 [(3471,[tN 0 m0]),(2171,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3677 [(2553,[tN 0 m0]),(2171,[tP 1 (m1 0 1)])],
  .comb 3678 [(2542,[tN 0 m0]),(2171,[tP 1 m0])],
  .comb 3679 [(3306,[tN 0 m0]),(2171,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 3680 [(3052,[tN 0 m0]),(2171,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3681 [(3013,[tN 0 m0]),(2171,[tN 0 (m1 3 1)])],
  .comb 3682 [(3666,[tN 0 m0]),(2171,[tP 1 (m2 1 1 3 1)])],
  .comb 3683 [(3408,[tN 0 m0]),(2171,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 3684 [(3681,[tN 0 m0]),(3675,[tN 0 m0])],
  .comb 3685 [(3671,[tP 1 m0]),(2543,[tP 1 (m2 2 1 3 1)])],
  .comb 3686 [(3657,[tP 1 m0]),(2543,[tP 1 (m2 1 1 3 1)])],
  .comb 3687 [(3582,[tP 1 m0]),(2543,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 3688 [(3039,[tP 1 m0]),(2543,[tP 1 (m1 1 1)])],
  .comb 3689 [(3096,[tP 1 m0]),(2543,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3690 [(2554,[tP 1 m0]),(2543,[tP 1 (m1 3 1)])],
  .comb 3691 [(3304,[tP 1 m0]),(2543,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 3692 [(2931,[tP 1 m0]),(2543,[tP 1 m0])],
  .comb 3693 [(3056,[tP 1 m0]),(2543,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3694 [(3018,[tP 1 m0]),(2543,[tP 1 (m2 0 1 3 1)])],
  .comb 3695 [(3327,[tP 1 m0]),(2543,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 3696 [(3388,[tP 1 m0]),(2543,[tN 0 (m1 2 1)])],
  .comb 3697 [(3543,[tP 1 m0]),(2543,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3698 [(3484,[tP 1 m0]),(2543,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3699 [(2592,[tP 1 m0]),(2543,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 3700 [(3694,[tP 1 m0]),(3690,[tN 0 (m1 0 1)])],
  .comb 3701 [(3672,[tP 1 m0]),(2545,[tN 0 (m2 2 1 3 1)])],
  .comb 3702 [(3659,[tP 1 m0]),(2545,[tP 1 (m2 1 1 3 1)])],
  .comb 3703 [(3583,[tP 1 m0]),(2545,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 3704 [(3242,[tP 1 m0]),(2545,[tN 0 (m1 2 1)])],
  .comb 3705 [(3294,[tP 1 m0]),(2545,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3706 [(3101,[tP 1 m0]),(2545,[tP 1 (m1 2 1)])],
  .comb 3707 [(2557,[tP 1 m0]),(2545,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 3708 [(3262,[tP 1 m0]),(2545,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3709 [(3486,[tP 1 m0]),(2545,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3710 [(3695,[tP 1 m0]),(2545,[tN 0 (m2 0 1 2 1)])],
  .comb 3711 [(3221,[tP 1 m0]),(2545,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 3712 [(3360,[tP 1 m0]),(2545,[tP 1 (m1 1 1)])],
  .comb 3713 [(3572,[tP 1 m0]),(2545,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3714 [(3711,[tN 0 m0]),(3707,[tN 0 (m1 0 1)])],
  .comb 3715 [(3642,[tN 0 m0]),(2734,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 3716 [(3687,[tN 0 m0]),(2734,[tN 0 (m2 0 1 3 1)])],
  .comb 3717 [(3037,[tN 0 m0]),(2734,[tN 0 (m1 3 1)])],
  .comb 3718 [(3244,[tN 0 m0]),(2734,[tP 1 (m2 0 1 1 1)])],
  .comb 3719 [(3295,[tN 0 m0]),(2734,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 3720 [(2705,[tN 0 m0]),(2734,[tP 1 (m1 3 1)])],
  .comb 3721 [(3523,[tN 0 m0]),(2734,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3722 [(3494,[tN 0 m0]),(2734,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3723 [(3269,[tN 0 m0]),(2734,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 3724 [(2744,[tN 0 m0]),(2734,[tP 1 (m1 1 1)])],
  .comb 3725 [(3328,[tN 0 m0]),(2734,[tN 0 (m2 2 1 3 1)])],
  .comb 3726 [(2943,[tN 0 m0]),(2734,[tN 0 (m1 0 1)])],
  .comb 3727 [(3224,[tN 0 m0]),(2734,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 3728 [(3727,[tN 0 m0]),(3724,[tP 1 m0])],
  .comb 3729 [(3611,[tP 1 m0]),(2933,[tN 0 (m2 2 1 3 1)])],
  .comb 3730 [(3598,[tP 1 m0]),(2933,[tP 1 (m2 1 1 3 1)])],
  .comb 3731 [(3243,[tP 1 m0]),(2933,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 3732 [(3718,[tP 1 m0]),(2933,[tN 0 (m2 1 1 2 1)])],
  .comb 3733 [(3297,[tP 1 m0]),(2933,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3734 [(2708,[tP 1 m0]),(2933,[tP 1 (m1 3 1)])],
  .comb 3735 [(3571,[tP 1 m0]),(2933,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 3736 [(3538,[tP 1 m0]),(2933,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3737 [(3271,[tP 1 m0]),(2933,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3738 [(3710,[tP 1 m0]),(2933,[tN 0 (m2 0 1 3 1)])],
  .comb 3739 [(2944,[tP 1 m0]),(2933,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 3740 [(3149,[tP 1 m0]),(2933,[tN 0 (m1 1 1)])],
  .comb 3741 [(3226,[tP 1 m0]),(2933,[tP 1 (m2 0 1 2 1)])],
  .comb 3742 [(3390,[tP 1 m0]),(2933,[tN 0 (m1 2 1)])],
  .comb 3743 [(3741,[tN 0 m0]),(3739,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 3744 [(3742,[tN 0 m0]),(3739,[tP 1 m0])],
  .comb 3745 [(3640,[tP 1 m0]),(2170,[tP 1 (m2 1 1 3 1)])],
  .comb 3746 [(3670,[tP 1 m0]),(2170,[tN 0 (m2 0 1 3 1)])],
  .comb 3747 [(3290,[tP 1 m0]),(2170,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 3748 [(3509,[tP 1 m0]),(2170,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3749 [(3614,[tP 1 m0]),(2170,[tP 1 (m2 0 1 1 1)])],
  .comb 3750 [(2835,[tP 1 m0]),(2170,[tN 0 (m1 0 1)])],
  .comb 3751 [(2181,[tP 1 m0]),(2170,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 3752 [(2741,[tP 1 m0]),(2170,[tP 1 (m1 1 1)])],
  .comb 3753 [(2732,[tP 1 m0]),(2170,[tP 1 m0])],
  .divGuard 3754 3753 2,
  .comb 3755 [(2845,[tP 1 m0]),(2170,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 3756 [(3500,[tP 1 m0]),(2170,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3757 [(3308,[tP 1 m0]),(2170,[tN 0 (m1 0 1)])],
  .comb 3758 [(3416,[tP 1 m0]),(2170,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3759 [(2813,[tP 1 m0]),(2170,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 3760 [(3725,[tP 1 m0]),(2170,[tP 1 (m2 0 1 2 1)])],
  .comb 3761 [(2777,[tP 1 m0]),(2170,[tN 0 m0])],
  .comb 3762 [(3759,[tP 1 m0]),(3751,[tP 1 m0])],
  .comb 3763 [(3685,[tP 1 m0]),(2172,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 3764 [(3627,[tP 1 m0]),(2172,[tN 0 (m2 1 1 3 1)])],
  .comb 3765 [(3729,[tP 1 m0]),(2172,[tN 0 (m2 0 1 1 1)])],
  .comb 3766 [(2693,[tP 1 m0]),(2172,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3767 [(3546,[tP 1 m0]),(2172,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 3768 [(3043,[tP 1 m0]),(2172,[tN 0 (m1 1 1)])],
  .comb 3769 [(2184,[tP 1 m0]),(2172,[tP 1 (m1 3 1)])],
  .comb 3770 [(3531,[tP 1 m0]),(2172,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3771 [(3303,[tP 1 m0]),(2172,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 3772 [(2940,[tP 1 m0]),(2172,[tP 1 (m1 0 1)])],
  .comb 3773 [(2930,[tP 1 m0]),(2172,[tP 1 m0])],
  .comb 3774 [(3053,[tP 1 m0]),(2172,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3775 [(3015,[tP 1 m0]),(2172,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 3776 [(3760,[tP 1 m0]),(2172,[tP 1 (m2 1 1 2 1)])],
  .comb 3777 [(3422,[tP 1 m0]),(2172,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3778 [(3775,[tP 1 m0]),(3769,[tP 1 m0])],
  .comb 3779 [(3628,[tP 1 m0]),(2358,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 3780 [(3702,[tP 1 m0]),(2358,[tP 1 (m2 0 1 3 1)])],
  .comb 3781 [(3730,[tP 1 m0]),(2358,[tP 1 (m2 0 1 2 1)])],
  .comb 3782 [(3292,[tP 1 m0]),(2358,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3783 [(3576,[tP 1 m0]),(2358,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 3784 [(3248,[tP 1 m0]),(2358,[tN 0 (m1 2 1)])],
  .comb 3785 [(3098,[tP 1 m0]),(2358,[tN 0 (m1 2 1)])],
  .comb 3786 [(2370,[tP 1 m0]),(2358,[tP 1 (m1 3 1)])],
  .comb 3787 [(3261,[tP 1 m0]),(2358,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 3788 [(3455,[tP 1 m0]),(2358,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3789 [(3369,[tP 1 m0]),(2358,[tN 0 (m1 3 1)])],
  .comb 3790 [(3219,[tP 1 m0]),(2358,[tP 1 (m2 2 1 3 1)])],
  .comb 3791 [(3359,[tP 1 m0]),(2358,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 3792 [(3653,[tP 1 m0]),(2358,[tP 1 (m2 1 1 2 1)])],
  .comb 3793 [(3552,[tP 1 m0]),(2358,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3794 [(3790,[tP 1 m0]),(3786,[tN 0 (m1 2 1)])],
  .comb 3795 [(3789,[tP 1 m0]),(3786,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 3796 [(3703,[tN 0 m0]),(2735,[tN 0 (m2 0 1 3 1)])],
  .comb 3797 [(3732,[tN 0 m0]),(2735,[tN 0 (m2 0 1 2 1)])],
  .comb 3798 [(3577,[tN 0 m0]),(2735,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3799 [(3749,[tN 0 m0]),(2735,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 3800 [(3296,[tN 0 m0]),(2735,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3801 [(3249,[tN 0 m0]),(2735,[tP 1 (m1 3 1)])],
  .comb 3802 [(2707,[tN 0 m0]),(2735,[tN 0 (m1 3 1)])],
  .comb 3803 [(3551,[tN 0 m0]),(2735,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk7 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step7_ok : checkStepChunk bank (deg3Guards 0) stepChunk7 = true := by
  unfold stepChunk7 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
