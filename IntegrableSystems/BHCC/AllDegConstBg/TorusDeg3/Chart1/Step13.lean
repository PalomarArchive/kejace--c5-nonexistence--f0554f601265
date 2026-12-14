module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step13_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step13_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step13_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step13_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step13_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step13_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step13_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step13_sub0 : List BankStep := [
  .comb 5843 [(5493,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 5844 [(5656,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 2)])],
  .comb 5845 [(5410,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 5846 [(5499,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub0 = true := by decide +kernel

def _p_Chart1_Step13_sub1 : List BankStep := [
  .comb 5847 [(4707,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 2)])],
  .comb 5848 [(5832,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m3 0 2 2 1 3 2)])],
  .comb 5849 [(5824,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 2 1 1 2 2),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 2 2 3),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 2 2 1)])],
  .comb 5850 [(5526,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub1 = true := by decide +kernel

def _p_Chart1_Step13_sub2 : List BankStep := [
  .comb 5851 [(5836,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 2)])],
  .comb 5852 [(5425,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 2 3 1)])],
  .comb 5853 [(5623,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 5854 [(5533,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub2 = true := by decide +kernel

def _p_Chart1_Step13_sub3 : List BankStep := [
  .comb 5855 [(5724,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 5856 [(5762,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 5857 [(5726,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 3 2 1)])],
  .comb 5858 [(5538,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub3 = true := by decide +kernel

def _p_Chart1_Step13_sub4 : List BankStep := [
  .comb 5859 [(5630,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 2)])],
  .comb 5860 [(5818,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 3 3 1)])],
  .comb 5861 [(5819,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 2 1 1 2 2 3 1)])],
  .comb 5862 [(5670,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub4 = true := by decide +kernel

def _p_Chart1_Step13_sub5 : List BankStep := [
  .comb 5863 [(5634,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 3 3 1)])],
  .comb 5864 [(5826,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])],
  .comb 5865 [(5820,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m3 0 1 2 3 3 1)])],
  .comb 5866 [(5548,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub5 = true := by decide +kernel

def _p_Chart1_Step13_sub6 : List BankStep := [
  .comb 5867 [(5822,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 3)])],
  .comb 5868 [(5721,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 5869 [(5823,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 1 1 2 2)])],
  .comb 5870 [(5825,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub6 = true := by decide +kernel

def _p_Chart1_Step13_sub7 : List BankStep := [
  .comb 5871 [(5839,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 2)])],
  .comb 5872 [(5532,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 5873 [(5828,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 2 3 1)])],
  .comb 5874 [(5831,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub7 = true := by decide +kernel

def _p_Chart1_Step13_sub8 : List BankStep := [
  .comb 5875 [(5833,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 2)])],
  .comb 5876 [(5834,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 1 3 1)])],
  .comb 5877 [(5835,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 5878 [(5625,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub8 = true := by decide +kernel

def _p_Chart1_Step13_sub9 : List BankStep := [
  .comb 5879 [(5553,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m3 0 1 1 2 2 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 3)])],
  .comb 5880 [(5554,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m3 0 2 1 1 2 2)])],
  .comb 5881 [(5648,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 5882 [(5551,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub9 = true := by decide +kernel

def _p_Chart1_Step13_sub10 : List BankStep := [
  .comb 5883 [(4725,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 2 3 1)])],
  .comb 5884 [(5559,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 2)])],
  .comb 5885 [(5560,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 3 3 1)])],
  .comb 5886 [(5562,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub10 = true := by decide +kernel

def _p_Chart1_Step13_sub11 : List BankStep := [
  .comb 5887 [(5657,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 5888 [(4706,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 5889 [(5838,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 2 1 1 2 2 3 2)])],
  .comb 5890 [(5827,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub11 = true := by decide +kernel

def _p_Chart1_Step13_sub12 : List BankStep := [
  .comb 5891 [(5571,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m4 0 1 1 2 2 2 3 2)])],
  .comb 5892 [(5665,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 3)])],
  .comb 5893 [(5577,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 2 3 2)])],
  .comb 5894 [(4714,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub12 = true := by decide +kernel

def _p_Chart1_Step13_sub13 : List BankStep := [
  .comb 5895 [(5506,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 2 2 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 3)])],
  .comb 5896 [(5507,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 2 2 1 3 1)])],
  .comb 5897 [(5510,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 5898 [(4721,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5469,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 2 2 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub13 = true := by decide +kernel

def _p_Chart1_Step13_sub14 : List BankStep := [
  .comb 5899 [(5698,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 1 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 5900 [(5607,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])],
  .comb 5901 [(5313,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 5902 [(5314,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub14 = true := by decide +kernel

def _p_Chart1_Step13_sub15 : List BankStep := [
  .comb 5903 [(5207,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 2)])],
  .comb 5904 [(5212,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 2)])],
  .comb 5905 [(5322,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 5906 [(5320,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub15 = true := by decide +kernel

def _p_Chart1_Step13_sub16 : List BankStep := [
  .comb 5907 [(5709,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 2)])],
  .comb 5908 [(5710,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 2 1 1 2 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 5909 [(5712,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 2)])],
  .comb 5910 [(5219,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub16 = true := by decide +kernel

def _p_Chart1_Step13_sub17 : List BankStep := [
  .comb 5911 [(5713,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1)])],
  .comb 5912 [(5718,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .comb 5913 [(5719,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 3 2)])],
  .comb 5914 [(5603,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub17 = true := by decide +kernel

def _p_Chart1_Step13_sub18 : List BankStep := [
  .comb 5915 [(5725,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 2 2 1 3 1)])],
  .comb 5916 [(5337,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])],
  .divGuard 5917 5916 1,
  .comb 5918 [(5756,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub18 = true := by decide +kernel

def _p_Chart1_Step13_sub19 : List BankStep := [
  .comb 5919 [(5755,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 2 1 2 2 2)])],
  .comb 5920 [(5727,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])],
  .comb 5921 [(5339,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 2 2 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1)])],
  .comb 5922 [(5728,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub19 = true := by decide +kernel

def _p_Chart1_Step13_sub20 : List BankStep := [
  .comb 5923 [(5729,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 5924 [(5733,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 2 3 1)])],
  .comb 5925 [(5344,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 2 1 2 2 1 3 1)])],
  .comb 5926 [(5343,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub20 = true := by decide +kernel

def _p_Chart1_Step13_sub21 : List BankStep := [
  .comb 5927 [(5315,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])],
  .comb 5928 [(5735,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 2 1 2 2 1 3 2)])],
  .comb 5929 [(5734,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 2 1 3 2 1 3 1)])],
  .comb 5930 [(5595,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub21 = true := by decide +kernel

def _p_Chart1_Step13_sub22 : List BankStep := [
  .comb 5931 [(5706,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 3 1 2 2 1 3 1)])],
  .comb 5932 [(5737,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1)])],
  .comb 5933 [(5705,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .divGuard 5934 5933 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub22 = true := by decide +kernel

def _p_Chart1_Step13_sub23 : List BankStep := [
  .comb 5935 [(5249,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .divGuard 5936 5935 1,
  .comb 5937 [(5741,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m3 0 2 1 1 2 1)])],
  .comb 5938 [(5736,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub23 = true := by decide +kernel

def _p_Chart1_Step13_sub24 : List BankStep := [
  .comb 5939 [(5715,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m3 0 2 1 3 2 2)])],
  .comb 5940 [(5717,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m3 0 3 1 2 2 2)])],
  .comb 5941 [(5749,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 5942 [(5748,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 2 3 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub24 = true := by decide +kernel

def _p_Chart1_Step13_sub25 : List BankStep := [
  .comb 5943 [(5356,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 5944 [(5754,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 5945 [(5760,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 5946 [(5767,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub25 = true := by decide +kernel

def _p_Chart1_Step13_sub26 : List BankStep := [
  .divGuard 5947 5946 1,
  .comb 5948 [(5768,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 5949 [(5366,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .divGuard 5950 5949 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub26 = true := by decide +kernel

def _p_Chart1_Step13_sub27 : List BankStep := [
  .comb 5951 [(5269,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .divGuard 5952 5951 1,
  .comb 5953 [(5763,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 2 1 3 2 2 3 1)])],
  .comb 5954 [(5764,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 2 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub27 = true := by decide +kernel

def _p_Chart1_Step13_sub28 : List BankStep := [
  .comb 5955 [(5766,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .comb 5956 [(5765,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 3 1 2 2 2 3 1)])],
  .comb 5957 [(5769,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 2 2 2 3 2)])],
  .comb 5958 [(5770,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 2 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub28 = true := by decide +kernel

def _p_Chart1_Step13_sub29 : List BankStep := [
  .comb 5959 [(5566,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 2 2)])],
  .comb 5960 [(5660,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 1 1 2 2)])],
  .comb 5961 [(5777,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 5962 [(5781,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub29 = true := by decide +kernel

def _p_Chart1_Step13_sub30 : List BankStep := [
  .comb 5963 [(5782,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m4 0 2 1 3 2 2 3 2)])],
  .comb 5964 [(5783,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m4 0 3 1 2 2 2 3 2)])],
  .comb 5965 [(5784,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 3 1 2 2 3 3 1)])],
  .comb 5966 [(5786,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m3 0 3 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub30 = true := by decide +kernel

def _p_Chart1_Step13_sub31 : List BankStep := [
  .comb 5967 [(5385,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])],
  .divGuard 5968 5967 1,
  .comb 5969 [(5386,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 5970 [(5388,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub31 = true := by decide +kernel

def _p_Chart1_Step13_sub32 : List BankStep := [
  .comb 5971 [(5793,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 5972 [(5794,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .comb 5973 [(5390,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .divGuard 5974 5973 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub32 = true := by decide +kernel

def _p_Chart1_Step13_sub33 : List BankStep := [
  .comb 5975 [(5300,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])],
  .divGuard 5976 5975 1,
  .comb 5977 [(5799,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .divGuard 5978 5977 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub33 = true := by decide +kernel

def _p_Chart1_Step13_sub34 : List BankStep := [
  .comb 5979 [(5800,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0])],
  .divGuard 5980 5979 1,
  .comb 5981 [(5801,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 1)])],
  .comb 5982 [(5802,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub34 = true := by decide +kernel

def _p_Chart1_Step13_sub35 : List BankStep := [
  .comb 5983 [(5803,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 1 1 2 3)])],
  .comb 5984 [(5806,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 5985 [(5399,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 1 1 2 2)])],
  .comb 5986 [(5401,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub35 = true := by decide +kernel

def _p_Chart1_Step13_sub36 : List BankStep := [
  .comb 5987 [(5807,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5757,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 2 2 1 3 1)])],
  .comb 5988 [(5964,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 5989 [(3744,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 5990 [(3761,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub36 = true := by decide +kernel

def _p_Chart1_Step13_sub37 : List BankStep := [
  .comb 5991 [(5811,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 5992 [(5646,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 5993 [(5926,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 1 1)])],
  .comb 5994 [(5928,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub37 = true := by decide +kernel

def _p_Chart1_Step13_sub38 : List BankStep := [
  .comb 5995 [(5882,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 5996 [(5931,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 5997 [(5552,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 5998 [(5881,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5982,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub38 = true := by decide +kernel

def _p_Chart1_Step13_sub39 : List BankStep := [
  .comb 5999 [(5635,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 6000 [(5963,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6001 [(3717,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6002 [(5925,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub39 = true := by decide +kernel

def _p_Chart1_Step13_sub40 : List BankStep := [
  .comb 6003 [(5913,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])],
  .comb 6004 [(3736,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6005 [(5547,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6006 [(5644,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub40 = true := by decide +kernel

def _p_Chart1_Step13_sub41 : List BankStep := [
  .comb 6007 [(5929,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6008 [(5907,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6009 [(5638,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5981,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6010 [(6008,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6003,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub41 = true := by decide +kernel

def _p_Chart1_Step13_sub42 : List BankStep := [
  .divGuard 6011 6010 3,
  .comb 6012 [(5899,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5911,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1)])],
  .divGuard 6013 6012 1,
  .comb 6014 [(5264,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3346,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub42 = true := by decide +kernel

def _p_Chart1_Step13_sub43 : List BankStep := [
  .divGuard 6015 6014 2,
  .comb 6016 [(5110,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2515,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1)])],
  .divGuard 6017 6016 2,
  .comb 6018 [(2862,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2725,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub43 = true := by decide +kernel

def _p_Chart1_Step13_sub44 : List BankStep := [
  .divGuard 6019 6018 2,
  .comb 6020 [(4241,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3348,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0])],
  .comb 6021 [(4297,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(6020,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .divGuard 6022 6021 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub44 = true := by decide +kernel

def _p_Chart1_Step13_sub45 : List BankStep := [
  .comb 6023 [(5411,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(6020,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6024 [(6023,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6022,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 1 1)])],
  .divGuard 6025 6024 0,
  .comb 6026 [(6019,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6022,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub45 = true := by decide +kernel

def _p_Chart1_Step13_sub46 : List BankStep := [
  .divGuard 6027 6026 0,
  .comb 6028 [(5908,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5914,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0])],
  .comb 6029 [(5848,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5851,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .divGuard 6030 6029 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub46 = true := by decide +kernel

def _p_Chart1_Step13_sub47 : List BankStep := [
  .comb 6031 [(5517,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5527,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0])],
  .comb 6032 [(5893,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(5527,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6033 [(6032,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(6031,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6034 [(5873,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub47 = true := by decide +kernel

def _p_Chart1_Step13_sub48 : List BankStep := [
  .comb 6035 [(3703,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6036 [(3734,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6037 [(5894,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6038 [(3533,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub48 = true := by decide +kernel

def _p_Chart1_Step13_sub49 : List BankStep := [
  .comb 6039 [(2898,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 6040 [(4580,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 6041 [(4569,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6042 [(3537,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub49 = true := by decide +kernel

def _p_Chart1_Step13_sub50 : List BankStep := [
  .comb 6043 [(5778,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6044 [(5570,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2773,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6045 [(5991,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 6046 [(3687,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub50 = true := by decide +kernel

def _p_Chart1_Step13_sub51 : List BankStep := [
  .comb 6047 [(5861,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6048 [(3791,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 6049 [(5841,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6050 [(6001,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub51 = true := by decide +kernel

def _p_Chart1_Step13_sub52 : List BankStep := [
  .comb 6051 [(3853,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6052 [(6038,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6053 [(3297,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 6054 [(3541,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub52 = true := by decide +kernel

def _p_Chart1_Step13_sub53 : List BankStep := [
  .comb 6055 [(5775,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])],
  .comb 6056 [(5569,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3168,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6057 [(5989,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 6058 [(5631,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub53 = true := by decide +kernel

def _p_Chart1_Step13_sub54 : List BankStep := [
  .comb 6059 [(5681,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 6060 [(3823,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6061 [(5817,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6062 [(3840,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub54 = true := by decide +kernel

def _p_Chart1_Step13_sub55 : List BankStep := [
  .comb 6063 [(3532,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6064 [(5130,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6065 [(6053,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6066 [(5771,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 3 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 2 3 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub55 = true := by decide +kernel

def _p_Chart1_Step13_sub56 : List BankStep := [
  .comb 6067 [(3298,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6068 [(5317,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6069 [(5776,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])],
  .comb 6070 [(5887,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2966,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub56 = true := by decide +kernel

def _p_Chart1_Step13_sub57 : List BankStep := [
  .comb 6071 [(5686,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6072 [(5785,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 2)])],
  .comb 6073 [(5860,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6074 [(5680,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub57 = true := by decide +kernel

def _p_Chart1_Step13_sub58 : List BankStep := [
  .comb 6075 [(6033,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 2)])],
  .comb 6076 [(3852,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6077 [(6039,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6078 [(3534,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub58 = true := by decide +kernel

def _p_Chart1_Step13_sub59 : List BankStep := [
  .comb 6079 [(5609,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1)])],
  .comb 6080 [(5563,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])],
  .comb 6081 [(5772,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6082 [(5515,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub59 = true := by decide +kernel

def _p_Chart1_Step13_sub60 : List BankStep := [
  .comb 6083 [(5871,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(2965,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 6084 [(3765,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 6085 [(5632,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6086 [(4567,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub60 = true := by decide +kernel

def _p_Chart1_Step13_sub61 : List BankStep := [
  .comb 6087 [(5773,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6088 [(5844,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1)])],
  .comb 6089 [(4433,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6090 [(6063,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub61 = true := by decide +kernel

def _p_Chart1_Step13_sub62 : List BankStep := [
  .comb 6091 [(3536,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6092 [(5687,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6093 [(5892,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 2)])],
  .comb 6094 [(4588,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub62 = true := by decide +kernel

def _p_Chart1_Step13_sub63 : List BankStep := [
  .comb 6095 [(5787,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 1 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 6096 [(5482,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2559,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 2)])],
  .comb 6097 [(5966,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 2),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6098 [(5990,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub63 = true := by decide +kernel

def _p_Chart1_Step13_sub64 : List BankStep := [
  .comb 6099 [(4590,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6100 [(4688,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 2)])],
  .comb 6101 [(3704,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6102 [(6090,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub64 = true := by decide +kernel

def _p_Chart1_Step13_sub65 : List BankStep := [
  .comb 6103 [(6052,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6104 [(6004,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6105 [(4582,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])],
  .comb 6106 [(5703,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub65 = true := by decide +kernel

def _p_Chart1_Step13_sub66 : List BankStep := [
  .comb 6107 [(5959,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 1 1)])],
  .comb 6108 [(5960,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6109 [(4491,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6110 [(3301,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(3169,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub66 = true := by decide +kernel

def _p_Chart1_Step13_sub67 : List BankStep := [
  .comb 6111 [(5312,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])],
  .comb 6112 [(4432,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])],
  .comb 6113 [(5702,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6114 [(5405,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub67 = true := by decide +kernel

def _p_Chart1_Step13_sub68 : List BankStep := [
  .comb 6115 [(6106,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])],
  .comb 6116 [(6068,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])],
  .comb 6117 [(6089,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6118 [(5704,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub68 = true := by decide +kernel

def _p_Chart1_Step13_sub69 : List BankStep := [
  .comb 6119 [(5845,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6120 [(4331,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])],
  .comb 6121 [(5613,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6122 [(5520,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub69 = true := by decide +kernel

def _p_Chart1_Step13_sub70 : List BankStep := [
  .comb 6123 [(3449,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6124 [(3450,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6125 [(6062,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 3 1)])],
  .comb 6126 [(6050,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub70 = true := by decide +kernel

def _p_Chart1_Step13_sub71 : List BankStep := [
  .comb 6127 [(6051,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 2 1 1 3 1)])],
  .comb 6128 [(6104,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 3 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 2 3 1)])],
  .comb 6129 [(6041,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 1 1 2 1)])],
  .comb 6130 [(6086,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub71 = true := by decide +kernel

def _p_Chart1_Step13_sub72 : List BankStep := [
  .comb 6131 [(6040,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 6132 [(5633,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 6133 [(5678,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 2 2 1)])],
  .comb 6134 [(5643,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub72 = true := by decide +kernel

def _p_Chart1_Step13_sub73 : List BankStep := [
  .comb 6135 [(5869,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 2 2 1)])],
  .comb 6136 [(6057,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 2)])],
  .comb 6137 [(6098,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 2 1 1 3 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 2 3 1)])],
  .comb 6138 [(6094,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub73 = true := by decide +kernel

def _p_Chart1_Step13_sub74 : List BankStep := [
  .comb 6139 [(5747,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 2 3 1)])],
  .comb 6140 [(5876,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 2 3 1)])],
  .comb 6141 [(5359,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 2)])],
  .comb 6142 [(5753,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub74 = true := by decide +kernel

def _p_Chart1_Step13_sub75 : List BankStep := [
  .comb 6143 [(4466,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 2)])],
  .comb 6144 [(5944,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6145 [(3496,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 6146 [(3497,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub75 = true := by decide +kernel

def _p_Chart1_Step13_sub76 : List BankStep := [
  .comb 6147 [(3264,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])],
  .comb 6148 [(2867,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6149 [(6060,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6150 [(6084,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub76 = true := by decide +kernel

def _p_Chart1_Step13_sub77 : List BankStep := [
  .comb 6151 [(6048,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6152 [(6036,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6153 [(6101,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6154 [(6076,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub77 = true := by decide +kernel

def _p_Chart1_Step13_sub78 : List BankStep := [
  .comb 6155 [(3843,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 1)])],
  .comb 6156 [(3781,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])],
  .comb 6157 [(3858,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 1 3 1)])],
  .comb 6158 [(3801,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub78 = true := by decide +kernel

def _p_Chart1_Step13_sub79 : List BankStep := [
  .comb 6159 [(3745,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 2)])],
  .comb 6160 [(3804,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])],
  .comb 6161 [(3715,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 2)])],
  .comb 6162 [(3820,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub79 = true := by decide +kernel

def _p_Chart1_Step13_sub80 : List BankStep := [
  .comb 6163 [(3732,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])],
  .comb 6164 [(3762,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 1)])],
  .comb 6165 [(6107,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 1 2)])],
  .comb 6166 [(6108,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub80 = true := by decide +kernel

def _p_Chart1_Step13_sub81 : List BankStep := [
  .comb 6167 [(3526,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 2)])],
  .comb 6168 [(5468,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 2 3 1)])],
  .comb 6169 [(3528,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 2)])],
  .comb 6170 [(5888,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub81 = true := by decide +kernel

def _p_Chart1_Step13_sub82 : List BankStep := [
  .comb 6171 [(3530,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6172 [(3293,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 6173 [(3294,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])],
  .comb 6174 [(2893,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub82 = true := by decide +kernel

def _p_Chart1_Step13_sub83 : List BankStep := [
  .comb 6175 [(2894,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6176 [(3531,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6177 [(6103,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 1 2 1 3 1)])],
  .comb 6178 [(6102,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub83 = true := by decide +kernel

def _p_Chart1_Step13_sub84 : List BankStep := [
  .comb 6179 [(6078,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 2 3 2)])],
  .comb 6180 [(6067,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 2 2 1 3 2)])],
  .comb 6181 [(6091,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 2 (_p_Chart1_Step13_m4 0 1 1 2 2 2 3 1)])],
  .comb 6182 [(6042,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub84 = true := by decide +kernel

def _p_Chart1_Step13_sub85 : List BankStep := [
  .comb 6183 [(6110,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 2 1 2 2 1 3 1)])],
  .comb 6184 [(6054,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 1 (_p_Chart1_Step13_m4 0 2 1 1 2 1 3 2)])],
  .comb 6185 [(6097,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 3 1 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 2 1 2)])],
  .comb 6186 [(6100,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub85 = true := by decide +kernel

def _p_Chart1_Step13_sub86 : List BankStep := [
  .comb 6187 [(5792,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(3417,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0])],
  .comb 6188 [(6167,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6123,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 3 1)])],
  .divGuard 6189 6188 1,
  .comb 6190 [(6168,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6123,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub86 = true := by decide +kernel

def _p_Chart1_Step13_sub87 : List BankStep := [
  .divGuard 6191 6190 1,
  .comb 6192 [(6176,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6123,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0])],
  .comb 6193 [(6143,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0]),(6112,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 1)])],
  .divGuard 6194 6193 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub87 = true := by decide +kernel

def _p_Chart1_Step13_sub88 : List BankStep := [
  .comb 6195 [(4417,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(6194,[_p_Chart1_Step13_tN 0 _p_Chart1_Step13_m0])],
  .comb 6196 [(6017,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(6195,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0])],
  .comb 6197 [(5608,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 3 1)])],
  .comb 6198 [(5700,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub88 = true := by decide +kernel

def _p_Chart1_Step13_sub89 : List BankStep := [
  .comb 6199 [(6115,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6200 [(6082,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6201 [(5843,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 2)])],
  .comb 6202 [(5494,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub89 = true := by decide +kernel

def _p_Chart1_Step13_sub90 : List BankStep := [
  .comb 6203 [(6116,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])],
  .comb 6204 [(6117,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6205 [(5903,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6206 [(5134,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub90 = true := by decide +kernel

def _p_Chart1_Step13_sub91 : List BankStep := [
  .comb 6207 [(5904,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 1 3 1)])],
  .comb 6208 [(5139,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 2 2)])],
  .comb 6209 [(5325,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 1)])],
  .comb 6210 [(5910,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub91 = true := by decide +kernel

def _p_Chart1_Step13_sub92 : List BankStep := [
  .comb 6211 [(6124,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 3 1)])],
  .comb 6212 [(2818,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6213 [(5152,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])],
  .comb 6214 [(6073,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub92 = true := by decide +kernel

def _p_Chart1_Step13_sub93 : List BankStep := [
  .comb 6215 [(6125,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 2 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 2 3 1)])],
  .comb 6216 [(6126,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])],
  .comb 6217 [(6127,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 2 1 1 2 1)])],
  .comb 6218 [(6128,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub93 = true := by decide +kernel

def _p_Chart1_Step13_sub94 : List BankStep := [
  .comb 6219 [(6130,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 2 1)])],
  .comb 6220 [(5437,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 2 2 3 1)])],
  .comb 6221 [(5864,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 2 2)])],
  .comb 6222 [(5639,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub94 = true := by decide +kernel

def _p_Chart1_Step13_sub95 : List BankStep := [
  .comb 6223 [(5939,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6224 [(6083,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 2)])],
  .comb 6225 [(6136,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 3 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 3 2)])],
  .comb 6226 [(6137,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub95 = true := by decide +kernel

def _p_Chart1_Step13_sub96 : List BankStep := [
  .comb 6227 [(6138,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 6228 [(5647,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 0 1 2 2)])],
  .comb 6229 [(5875,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6230 [(5176,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub96 = true := by decide +kernel

def _p_Chart1_Step13_sub97 : List BankStep := [
  .comb 6231 [(6141,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m2 1 1 3 1)])],
  .comb 6232 [(6142,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m1 0 2)])],
  .comb 6233 [(6144,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m2 0 1 1 1)])],
  .comb 6234 [(6145,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub97 = true := by decide +kernel

def _p_Chart1_Step13_sub98 : List BankStep := [
  .comb 6235 [(6146,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 2 1 3 1)])],
  .comb 6236 [(6147,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 3 1)])],
  .comb 6237 [(6148,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 1 2 1)])],
  .comb 6238 [(6150,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 2 2 1),_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub98 = true := by decide +kernel

def _p_Chart1_Step13_sub99 : List BankStep := [
  .comb 6239 [(6151,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m3 0 1 1 1 2 2)])],
  .comb 6240 [(6152,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 2 3 1)])],
  .comb 6241 [(6153,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 2 2 3 1)])],
  .comb 6242 [(6154,[_p_Chart1_Step13_tP 1 _p_Chart1_Step13_m0]),(2792,[_p_Chart1_Step13_tP 1 (_p_Chart1_Step13_m3 0 1 1 2 3 1),_p_Chart1_Step13_tN 0 (_p_Chart1_Step13_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step13_sub99 = true := by decide +kernel

def stepChunk13 : List BankStep := _p_Chart1_Step13_sub0 ++ _p_Chart1_Step13_sub1 ++ _p_Chart1_Step13_sub2 ++ _p_Chart1_Step13_sub3 ++ _p_Chart1_Step13_sub4 ++ _p_Chart1_Step13_sub5 ++ _p_Chart1_Step13_sub6 ++ _p_Chart1_Step13_sub7 ++ _p_Chart1_Step13_sub8 ++ _p_Chart1_Step13_sub9 ++ _p_Chart1_Step13_sub10 ++ _p_Chart1_Step13_sub11 ++ _p_Chart1_Step13_sub12 ++ _p_Chart1_Step13_sub13 ++ _p_Chart1_Step13_sub14 ++ _p_Chart1_Step13_sub15 ++ _p_Chart1_Step13_sub16 ++ _p_Chart1_Step13_sub17 ++ _p_Chart1_Step13_sub18 ++ _p_Chart1_Step13_sub19 ++ _p_Chart1_Step13_sub20 ++ _p_Chart1_Step13_sub21 ++ _p_Chart1_Step13_sub22 ++ _p_Chart1_Step13_sub23 ++ _p_Chart1_Step13_sub24 ++ _p_Chart1_Step13_sub25 ++ _p_Chart1_Step13_sub26 ++ _p_Chart1_Step13_sub27 ++ _p_Chart1_Step13_sub28 ++ _p_Chart1_Step13_sub29 ++ _p_Chart1_Step13_sub30 ++ _p_Chart1_Step13_sub31 ++ _p_Chart1_Step13_sub32 ++ _p_Chart1_Step13_sub33 ++ _p_Chart1_Step13_sub34 ++ _p_Chart1_Step13_sub35 ++ _p_Chart1_Step13_sub36 ++ _p_Chart1_Step13_sub37 ++ _p_Chart1_Step13_sub38 ++ _p_Chart1_Step13_sub39 ++ _p_Chart1_Step13_sub40 ++ _p_Chart1_Step13_sub41 ++ _p_Chart1_Step13_sub42 ++ _p_Chart1_Step13_sub43 ++ _p_Chart1_Step13_sub44 ++ _p_Chart1_Step13_sub45 ++ _p_Chart1_Step13_sub46 ++ _p_Chart1_Step13_sub47 ++ _p_Chart1_Step13_sub48 ++ _p_Chart1_Step13_sub49 ++ _p_Chart1_Step13_sub50 ++ _p_Chart1_Step13_sub51 ++ _p_Chart1_Step13_sub52 ++ _p_Chart1_Step13_sub53 ++ _p_Chart1_Step13_sub54 ++ _p_Chart1_Step13_sub55 ++ _p_Chart1_Step13_sub56 ++ _p_Chart1_Step13_sub57 ++ _p_Chart1_Step13_sub58 ++ _p_Chart1_Step13_sub59 ++ _p_Chart1_Step13_sub60 ++ _p_Chart1_Step13_sub61 ++ _p_Chart1_Step13_sub62 ++ _p_Chart1_Step13_sub63 ++ _p_Chart1_Step13_sub64 ++ _p_Chart1_Step13_sub65 ++ _p_Chart1_Step13_sub66 ++ _p_Chart1_Step13_sub67 ++ _p_Chart1_Step13_sub68 ++ _p_Chart1_Step13_sub69 ++ _p_Chart1_Step13_sub70 ++ _p_Chart1_Step13_sub71 ++ _p_Chart1_Step13_sub72 ++ _p_Chart1_Step13_sub73 ++ _p_Chart1_Step13_sub74 ++ _p_Chart1_Step13_sub75 ++ _p_Chart1_Step13_sub76 ++ _p_Chart1_Step13_sub77 ++ _p_Chart1_Step13_sub78 ++ _p_Chart1_Step13_sub79 ++ _p_Chart1_Step13_sub80 ++ _p_Chart1_Step13_sub81 ++ _p_Chart1_Step13_sub82 ++ _p_Chart1_Step13_sub83 ++ _p_Chart1_Step13_sub84 ++ _p_Chart1_Step13_sub85 ++ _p_Chart1_Step13_sub86 ++ _p_Chart1_Step13_sub87 ++ _p_Chart1_Step13_sub88 ++ _p_Chart1_Step13_sub89 ++ _p_Chart1_Step13_sub90 ++ _p_Chart1_Step13_sub91 ++ _p_Chart1_Step13_sub92 ++ _p_Chart1_Step13_sub93 ++ _p_Chart1_Step13_sub94 ++ _p_Chart1_Step13_sub95 ++ _p_Chart1_Step13_sub96 ++ _p_Chart1_Step13_sub97 ++ _p_Chart1_Step13_sub98 ++ _p_Chart1_Step13_sub99

theorem step13_ok : checkStepChunk bank (deg3Guards 1) stepChunk13 = true := by
  unfold stepChunk13 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
