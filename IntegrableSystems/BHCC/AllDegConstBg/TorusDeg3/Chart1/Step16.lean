module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step16_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step16_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step16_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step16_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step16_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step16_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step16_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step16_sub0 : List BankStep := [
  .comb 6833 [(5796,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 5 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 3 4)])],
  .comb 6834 [(5983,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 3 2 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 2)])],
  .comb 6835 [(5805,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 1 3 1)])],
  .comb 6836 [(5984,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub0 = true := by decide +kernel

def _p_Chart1_Step16_sub1 : List BankStep := [
  .comb 6837 [(6671,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 1 3 2)])],
  .comb 6838 [(5985,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 3 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 3 3 1)])],
  .comb 6839 [(5400,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 1 3 1)])],
  .comb 6840 [(5986,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub1 = true := by decide +kernel

def _p_Chart1_Step16_sub2 : List BankStep := [
  .comb 6841 [(5898,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 1 2 1)])],
  .comb 6842 [(6013,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 4 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 5 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 1 4 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 2 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 1 2 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 2 3 2)])],
  .comb 6843 [(5512,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 2 3 2)])],
  .divGuard 6844 6843 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub2 = true := by decide +kernel

def _p_Chart1_Step16_sub3 : List BankStep := [
  .comb 6845 [(5699,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 1 3 2)])],
  .comb 6846 [(5311,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 2 3 1)])],
  .comb 6847 [(6470,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 1 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 1 2 2)])],
  .comb 6848 [(4718,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub3 = true := by decide +kernel

def _p_Chart1_Step16_sub4 : List BankStep := [
  .comb 6849 [(6705,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1)])],
  .comb 6850 [(6614,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3)])],
  .comb 6851 [(6615,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 2 3 2)])],
  .comb 6852 [(6573,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub4 = true := by decide +kernel

def _p_Chart1_Step16_sub5 : List BankStep := [
  .comb 6853 [(5211,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 2 1 3 2)])],
  .comb 6854 [(6476,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 2 2 4)])],
  .comb 6855 [(6606,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 1 3 4)])],
  .comb 6856 [(5909,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub5 = true := by decide +kernel

def _p_Chart1_Step16_sub6 : List BankStep := [
  .comb 6857 [(5221,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 1 3 1)])],
  .comb 6858 [(5714,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 1)])],
  .comb 6859 [(6706,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 3)])],
  .comb 6860 [(6583,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub6 = true := by decide +kernel

def _p_Chart1_Step16_sub7 : List BankStep := [
  .comb 6861 [(6584,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 1)])],
  .comb 6862 [(5919,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 6 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 4 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step16_tN 2 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2)])],
  .comb 6863 [(6707,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3)])],
  .comb 6864 [(6709,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub7 = true := by decide +kernel

def _p_Chart1_Step16_sub8 : List BankStep := [
  .comb 6865 [(6708,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 7 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 3)])],
  .comb 6866 [(6710,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 2 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 3 3 2)])],
  .comb 6867 [(6711,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 3 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 3 2 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2)])],
  .comb 6868 [(6625,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub8 = true := by decide +kernel

def _p_Chart1_Step16_sub9 : List BankStep := [
  .comb 6869 [(6626,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 2 3 3)])],
  .comb 6870 [(6712,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 2)])],
  .comb 6871 [(6713,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1)])],
  .comb 6872 [(6487,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub9 = true := by decide +kernel

def _p_Chart1_Step16_sub10 : List BankStep := [
  .comb 6873 [(6627,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2)])],
  .comb 6874 [(6714,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 5 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 3 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 2)])],
  .comb 6875 [(6715,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 1)])],
  .comb 6876 [(6716,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub10 = true := by decide +kernel

def _p_Chart1_Step16_sub11 : List BankStep := [
  .comb 6877 [(6717,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 1)])],
  .comb 6878 [(6629,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 3)])],
  .comb 6879 [(6630,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 6 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 3)])],
  .comb 6880 [(6631,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub11 = true := by decide +kernel

def _p_Chart1_Step16_sub12 : List BankStep := [
  .comb 6881 [(6325,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 1)])],
  .comb 6882 [(6632,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 3 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2)])],
  .comb 6883 [(6718,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 4 1 5 2 3 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 2 1 7 2 2 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 2 1 5 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tP 3 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1)])],
  .comb 6884 [(6721,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub12 = true := by decide +kernel

def _p_Chart1_Step16_sub13 : List BankStep := [
  .comb 6885 [(6719,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 6 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 4)])],
  .comb 6886 [(6720,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 5 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 6 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 3)])],
  .comb 6887 [(6636,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 3)])],
  .comb 6888 [(6499,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub13 = true := by decide +kernel

def _p_Chart1_Step16_sub14 : List BankStep := [
  .comb 6889 [(6723,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 1 1 5 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 1 1 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 3)])],
  .comb 6890 [(6722,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1)])],
  .comb 6891 [(6639,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 5 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3)])],
  .comb 6892 [(5998,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub14 = true := by decide +kernel

def _p_Chart1_Step16_sub15 : List BankStep := [
  .comb 6893 [(6726,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 3 3 2)])],
  .comb 6894 [(6727,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 1)])],
  .comb 6895 [(6501,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 2 2)])],
  .comb 6896 [(6640,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 2 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 2 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub15 = true := by decide +kernel

def _p_Chart1_Step16_sub16 : List BankStep := [
  .comb 6897 [(6742,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3)])],
  .comb 6898 [(6731,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3)])],
  .comb 6899 [(6730,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3)])],
  .comb 6900 [(6729,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub16 = true := by decide +kernel

def _p_Chart1_Step16_sub17 : List BankStep := [
  .comb 6901 [(6728,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 3)])],
  .comb 6902 [(6647,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 3)])],
  .comb 6903 [(6586,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2)])],
  .comb 6904 [(6565,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 4 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 6 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub17 = true := by decide +kernel

def _p_Chart1_Step16_sub18 : List BankStep := [
  .comb 6905 [(6648,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 2 3 2)])],
  .comb 6906 [(6733,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 4)])],
  .comb 6907 [(6755,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3)])],
  .comb 6908 [(6732,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub18 = true := by decide +kernel

def _p_Chart1_Step16_sub19 : List BankStep := [
  .comb 6909 [(6760,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3)])],
  .comb 6910 [(6653,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 4 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 6 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 1 3 3)])],
  .comb 6911 [(6654,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 2 3 1)])],
  .comb 6912 [(6588,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 5 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 3 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 7 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 6 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 6 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 4 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub19 = true := by decide +kernel

def _p_Chart1_Step16_sub20 : List BankStep := [
  .comb 6913 [(6578,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 2)])],
  .comb 6914 [(6749,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 4 3 1)])],
  .comb 6915 [(6579,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 2 4)])],
  .comb 6916 [(6672,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 6 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 4 2 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub20 = true := by decide +kernel

def _p_Chart1_Step16_sub21 : List BankStep := [
  .comb 6917 [(6674,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 2 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 2 2)])],
  .comb 6918 [(6580,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 2)])],
  .comb 6919 [(6678,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 3 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 1 2 2 1 3 2)])],
  .comb 6920 [(6750,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 1 1 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 6 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub21 = true := by decide +kernel

def _p_Chart1_Step16_sub22 : List BankStep := [
  .comb 6921 [(6736,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 2 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 1 2 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 1 3 4)])],
  .comb 6922 [(6748,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 2)])],
  .comb 6923 [(6737,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 2)])],
  .comb 6924 [(6738,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub22 = true := by decide +kernel

def _p_Chart1_Step16_sub23 : List BankStep := [
  .comb 6925 [(6739,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 1)])],
  .comb 6926 [(6740,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 5 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 5 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 4)])],
  .comb 6927 [(6694,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1)])],
  .comb 6928 [(6741,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub23 = true := by decide +kernel

def _p_Chart1_Step16_sub24 : List BankStep := [
  .comb 6929 [(6761,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 4 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 3 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 4 2 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 1 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2)])],
  .comb 6930 [(6743,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 6 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 1 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 1 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 1)])],
  .comb 6931 [(6763,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 3 2 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2)])],
  .comb 6932 [(6662,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub24 = true := by decide +kernel

def _p_Chart1_Step16_sub25 : List BankStep := [
  .comb 6933 [(6691,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 6 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 1)])],
  .comb 6934 [(6689,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 1 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 6 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 3 3 2)])],
  .comb 6935 [(6766,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 6 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 4 2 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1)])],
  .comb 6936 [(6687,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 5 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub25 = true := by decide +kernel

def _p_Chart1_Step16_sub26 : List BankStep := [
  .comb 6937 [(6764,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 4 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 6 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 6 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 4 2 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 1)])],
  .comb 6938 [(6700,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 5 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 5 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 2)])],
  .comb 6939 [(6758,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 4)])],
  .comb 6940 [(6702,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub26 = true := by decide +kernel

def _p_Chart1_Step16_sub27 : List BankStep := [
  .comb 6941 [(6703,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 1 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 3)])],
  .comb 6942 [(6767,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3)])],
  .comb 6943 [(6754,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 5 1 4 2 3 3 3),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 4 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 6 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 2)])],
  .comb 6944 [(6762,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 3 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 3 2 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub27 = true := by decide +kernel

def _p_Chart1_Step16_sub28 : List BankStep := [
  .comb 6945 [(6550,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 5 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 5 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 1 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 3 3 2)])],
  .comb 6946 [(6551,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 5 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 4 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 2 2 3 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 3 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 6 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 5 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 4 2 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 3 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 4 3 1)])],
  .comb 6947 [(6607,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 6 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 6 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 6 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 4 2 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 5 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 3 2 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 1)])],
  .comb 6948 [(6608,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 4 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 4 2 5 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 6 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 5 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 7 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 6 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 6 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 5 2 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 4 2 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 4 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub28 = true := by decide +kernel

def _p_Chart1_Step16_sub29 : List BankStep := [
  .comb 6949 [(6576,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 3 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 1 3 5)])],
  .comb 6950 [(6753,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 5 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 1 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 7 2 2 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 5 2 1 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 4 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 5),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 6 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 4 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 3 3 2)])],
  .comb 6951 [(6679,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 6 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 6 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 6 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 5 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 5 2 2 3 3),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 1 4 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 4 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 5 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 3 2 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 2 2 3 3 1)])],
  .comb 6952 [(6751,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub29 = true := by decide +kernel

def _p_Chart1_Step16_sub30 : List BankStep := [
  .comb 6953 [(6681,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 6 1 3 2 2 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 5 1 4 2 2 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 5 1 3 2 3 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 5 1 2 2 2 3 1),_p_Chart1_Step16_tN 2 (_p_Chart1_Step16_m4 0 4 1 3 2 2 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 4 1 2 2 3 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 3 1 6 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 5 2 2 3 2),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 3 1 4 2 1 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 3 1 4 2 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 3 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m4 0 2 1 5 2 1 3 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 3 2 1)])],
  .comb 6954 [(6752,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6773,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 5 1 3 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 4 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 4 1 1 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 5 2 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 3 1 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 3 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 5 2 1 3 4),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 2 1 5 3 5),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 2 1 3 3 5),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 2 1 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 1 2 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 1 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 4),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 2 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 2 3 3)])],
  .comb 6955 [(6904,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 1)])],
  .comb 6956 [(6830,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub30 = true := by decide +kernel

def _p_Chart1_Step16_sub31 : List BankStep := [
  .comb 6957 [(6912,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 1 3 1)])],
  .comb 6958 [(6913,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 1 3 1)])],
  .comb 6959 [(6919,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 1)])],
  .comb 6960 [(6874,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub31 = true := by decide +kernel

def _p_Chart1_Step16_sub32 : List BankStep := [
  .comb 6961 [(6871,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 1)])],
  .comb 6962 [(6872,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 2 3 1)])],
  .comb 6963 [(6870,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 1 3 2)])],
  .comb 6964 [(6853,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub32 = true := by decide +kernel

def _p_Chart1_Step16_sub33 : List BankStep := [
  .comb 6965 [(3870,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 1)])],
  .comb 6966 [(6936,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 2 3 2)])],
  .comb 6967 [(6881,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 1 2 2)])],
  .comb 6968 [(6934,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub33 = true := by decide +kernel

def _p_Chart1_Step16_sub34 : List BankStep := [
  .comb 6969 [(6933,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1)])],
  .comb 6970 [(4462,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 2 1)])],
  .comb 6971 [(6945,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 2 1 3 2)])],
  .comb 6972 [(6949,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub34 = true := by decide +kernel

def _p_Chart1_Step16_sub35 : List BankStep := [
  .comb 6973 [(6950,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 1 3 1)])],
  .comb 6974 [(6888,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6844,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 1)])],
  .comb 6975 [(6954,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6892,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 1)])],
  .comb 6976 [(6946,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6918,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub35 = true := by decide +kernel

def _p_Chart1_Step16_sub36 : List BankStep := [
  .comb 6977 [(6953,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6918,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])],
  .comb 6978 [(6947,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6916,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 2 1)])],
  .comb 6979 [(6948,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6916,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 1 1)])],
  .comb 6980 [(6951,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6916,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub36 = true := by decide +kernel

def _p_Chart1_Step16_sub37 : List BankStep := [
  .comb 6981 [(6976,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6917,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])],
  .comb 6982 [(6977,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6917,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])],
  .comb 6983 [(6978,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6915,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 2 1)])],
  .comb 6984 [(6979,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6915,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub37 = true := by decide +kernel

def _p_Chart1_Step16_sub38 : List BankStep := [
  .comb 6985 [(6980,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6915,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 1)])],
  .comb 6986 [(6957,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6920,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 1 3 1)])],
  .comb 6987 [(6973,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6920,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 3 1)])],
  .comb 6988 [(6975,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6921,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub38 = true := by decide +kernel

def _p_Chart1_Step16_sub39 : List BankStep := [
  .comb 6989 [(6952,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(6923,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])],
  .comb 6990 [(6972,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6958,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 3 1)])],
  .comb 6991 [(6988,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6922,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 3 1)])],
  .comb 6992 [(6986,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6959,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub39 = true := by decide +kernel

def _p_Chart1_Step16_sub40 : List BankStep := [
  .comb 6993 [(6926,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6859,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 3 1)])],
  .divGuard 6994 6993 2,
  .comb 6995 [(6928,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(6859,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0])],
  .comb 6996 [(6805,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub40 = true := by decide +kernel

def _p_Chart1_Step16_sub41 : List BankStep := [
  .comb 6997 [(5171,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 1)])],
  .comb 6998 [(3589,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 3 2)])],
  .divGuard 6999 6998 3,
  .divGuard 7000 6999 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub41 = true := by decide +kernel

def _p_Chart1_Step16_sub42 : List BankStep := [
  .divGuard 7001 7000 5,
  .comb 7002 [(6807,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 0 1)])],
  .comb 7003 [(3592,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m1 2 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 2 1 3 1),_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0])],
  .divGuard 7004 7003 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub42 = true := by decide +kernel

def _p_Chart1_Step16_sub43 : List BankStep := [
  .divGuard 7005 7004 4,
  .divGuard 7006 7005 5,
  .comb 7007 [(3596,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 2 1 3 1),_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0])],
  .divGuard 7008 7007 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub43 = true := by decide +kernel

def _p_Chart1_Step16_sub44 : List BankStep := [
  .divGuard 7009 7008 4,
  .divGuard 7010 7009 5,
  .comb 7011 [(3601,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 3 1)])],
  .divGuard 7012 7011 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub44 = true := by decide +kernel

def _p_Chart1_Step16_sub45 : List BankStep := [
  .divGuard 7013 7012 4,
  .divGuard 7014 7013 5,
  .comb 7015 [(5118,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tP 2 _p_Chart1_Step16_m0])],
  .divGuard 7016 7015 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub45 = true := by decide +kernel

def _p_Chart1_Step16_sub46 : List BankStep := [
  .divGuard 7017 7016 5,
  .comb 7018 [(6821,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 2 1)])],
  .comb 7019 [(6824,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 0 1)])],
  .comb 7020 [(6820,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 1 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub46 = true := by decide +kernel

def _p_Chart1_Step16_sub47 : List BankStep := [
  .comb 7021 [(6992,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 2 1 1 2 2),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 1 1 2 2 2)])],
  .comb 7022 [(5113,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)]),(2472,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m1 2 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m1 3 1)])],
  .comb 7023 [(6836,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 1)])],
  .comb 7024 [(6840,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(2472,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub47 = true := by decide +kernel

def _p_Chart1_Step16_sub48 : List BankStep := [
  .comb 7025 [(6774,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m3 0 1 1 2 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 3 1)])],
  .comb 7026 [(6776,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 1 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 2 3 1)])],
  .comb 7027 [(6997,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 2 2 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 2 4 3 1)])],
  .divGuard 7028 7027 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub48 = true := by decide +kernel

def _p_Chart1_Step16_sub49 : List BankStep := [
  .comb 7029 [(5085,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 1 1 2 1 3 2)])],
  .comb 7030 [(7022,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 2 2 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 2 3 1)])],
  .comb 7031 [(5177,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 3 2 1 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 1 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 2 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 1 1 2 3 3 2)])],
  .comb 7032 [(5179,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m1 1 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 2 2 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub49 = true := by decide +kernel

def _p_Chart1_Step16_sub50 : List BankStep := [
  .comb 7033 [(6956,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 1)])],
  .comb 7034 [(4480,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 3 1)])],
  .comb 7035 [(5675,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 2 1 3 3 1),_p_Chart1_Step16_tN 1 (_p_Chart1_Step16_m3 0 1 1 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 1 1)])],
  .comb 7036 [(6837,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub50 = true := by decide +kernel

def _p_Chart1_Step16_sub51 : List BankStep := [
  .comb 7037 [(5108,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 2 1)])],
  .comb 7038 [(7024,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 2 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 4 3 1)])],
  .comb 7039 [(6845,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 2 2 3 1)])],
  .comb 7040 [(5103,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub51 = true := by decide +kernel

def _p_Chart1_Step16_sub52 : List BankStep := [
  .comb 7041 [(6847,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 1 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 0 1 2 2)])],
  .divGuard 7042 7041 2,
  .comb 7043 [(6852,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 3 3 1),_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2)])],
  .comb 7044 [(6855,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub52 = true := by decide +kernel

def _p_Chart1_Step16_sub53 : List BankStep := [
  .comb 7045 [(6893,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 1 3 1)])],
  .comb 7046 [(6894,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m2 0 1 1 2)])],
  .comb 7047 [(6895,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 2 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 1 1 1 2 1)])],
  .comb 7048 [(7021,[_p_Chart1_Step16_tP 1 _p_Chart1_Step16_m0]),(7017,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 1 3 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step16_tP 4 (_p_Chart1_Step16_m3 0 2 1 2 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 2 2 4 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m3 0 2 2 3 3 4),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m3 0 1 1 4 2 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step16_tN 3 (_p_Chart1_Step16_m3 0 1 1 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m4 0 1 1 1 2 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub53 = true := by decide +kernel

def _p_Chart1_Step16_sub54 : List BankStep := [
  .comb 7049 [(3576,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(3313,[_p_Chart1_Step16_tN 0 (_p_Chart1_Step16_m1 1 1)])],
  .divGuard 7050 7049 0,
  .divGuard 7051 7050 4,
  .divGuard 7052 7051 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub54 = true := by decide +kernel

def _p_Chart1_Step16_sub55 : List BankStep := [
  .comb 7053 [(6804,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(3313,[_p_Chart1_Step16_tP 1 (_p_Chart1_Step16_m2 1 1 3 1)])],
  .comb 7054 [(6806,[_p_Chart1_Step16_tN 0 _p_Chart1_Step16_m0]),(3313,[_p_Chart1_Step16_tP 2 (_p_Chart1_Step16_m1 3 1)])],
  .divGuard 7055 7054 1,
  .divGuard 7056 7055 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step16_sub55 = true := by decide +kernel

def stepChunk16 : List BankStep := _p_Chart1_Step16_sub0 ++ _p_Chart1_Step16_sub1 ++ _p_Chart1_Step16_sub2 ++ _p_Chart1_Step16_sub3 ++ _p_Chart1_Step16_sub4 ++ _p_Chart1_Step16_sub5 ++ _p_Chart1_Step16_sub6 ++ _p_Chart1_Step16_sub7 ++ _p_Chart1_Step16_sub8 ++ _p_Chart1_Step16_sub9 ++ _p_Chart1_Step16_sub10 ++ _p_Chart1_Step16_sub11 ++ _p_Chart1_Step16_sub12 ++ _p_Chart1_Step16_sub13 ++ _p_Chart1_Step16_sub14 ++ _p_Chart1_Step16_sub15 ++ _p_Chart1_Step16_sub16 ++ _p_Chart1_Step16_sub17 ++ _p_Chart1_Step16_sub18 ++ _p_Chart1_Step16_sub19 ++ _p_Chart1_Step16_sub20 ++ _p_Chart1_Step16_sub21 ++ _p_Chart1_Step16_sub22 ++ _p_Chart1_Step16_sub23 ++ _p_Chart1_Step16_sub24 ++ _p_Chart1_Step16_sub25 ++ _p_Chart1_Step16_sub26 ++ _p_Chart1_Step16_sub27 ++ _p_Chart1_Step16_sub28 ++ _p_Chart1_Step16_sub29 ++ _p_Chart1_Step16_sub30 ++ _p_Chart1_Step16_sub31 ++ _p_Chart1_Step16_sub32 ++ _p_Chart1_Step16_sub33 ++ _p_Chart1_Step16_sub34 ++ _p_Chart1_Step16_sub35 ++ _p_Chart1_Step16_sub36 ++ _p_Chart1_Step16_sub37 ++ _p_Chart1_Step16_sub38 ++ _p_Chart1_Step16_sub39 ++ _p_Chart1_Step16_sub40 ++ _p_Chart1_Step16_sub41 ++ _p_Chart1_Step16_sub42 ++ _p_Chart1_Step16_sub43 ++ _p_Chart1_Step16_sub44 ++ _p_Chart1_Step16_sub45 ++ _p_Chart1_Step16_sub46 ++ _p_Chart1_Step16_sub47 ++ _p_Chart1_Step16_sub48 ++ _p_Chart1_Step16_sub49 ++ _p_Chart1_Step16_sub50 ++ _p_Chart1_Step16_sub51 ++ _p_Chart1_Step16_sub52 ++ _p_Chart1_Step16_sub53 ++ _p_Chart1_Step16_sub54 ++ _p_Chart1_Step16_sub55

theorem step16_ok : checkStepChunk bank (deg3Guards 1) stepChunk16 = true := by
  unfold stepChunk16 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
