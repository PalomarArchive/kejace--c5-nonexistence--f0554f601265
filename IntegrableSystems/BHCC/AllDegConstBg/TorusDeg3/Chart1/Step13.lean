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
  .comb 5843 [(5493,[tP 1 m0]),(5469,[tP 1 (m2 1 1 3 1)])],
  .comb 5844 [(5656,[tP 1 m0]),(5469,[tP 1 (m2 1 1 2 2)])],
  .comb 5845 [(5410,[tP 1 m0]),(5469,[tP 1 (m2 0 1 1 1)])],
  .comb 5846 [(5499,[tP 1 m0]),(5469,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 5847 [(4707,[tP 1 m0]),(5469,[tN 0 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 5848 [(5832,[tP 1 m0]),(5469,[tP 2 (m3 0 2 2 1 3 2)])],
  .comb 5849 [(5824,[tP 1 m0]),(5469,[tN 0 (m3 0 2 1 1 2 2),tP 1 (m2 0 2 2 3),tP 1 (m2 0 2 2 1)])],
  .comb 5850 [(5526,[tP 1 m0]),(5469,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 5851 [(5836,[tP 1 m0]),(5469,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 5852 [(5425,[tP 1 m0]),(5469,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 5853 [(5623,[tP 1 m0]),(5469,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5854 [(5533,[tP 1 m0]),(5469,[tP 1 (m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 5855 [(5724,[tP 1 m0]),(5469,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5856 [(5762,[tP 1 m0]),(5469,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5857 [(5726,[tP 1 m0]),(5469,[tP 1 (m3 0 1 1 3 2 1)])],
  .comb 5858 [(5538,[tP 1 m0]),(5469,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 5859 [(5630,[tP 1 m0]),(5469,[tP 1 (m2 1 1 2 2)])],
  .comb 5860 [(5818,[tP 1 m0]),(5469,[tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5861 [(5819,[tP 1 m0]),(5469,[tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5862 [(5670,[tP 1 m0]),(5469,[tP 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 5863 [(5634,[tP 1 m0]),(5469,[tN 0 (m3 1 1 2 3 3 1)])],
  .comb 5864 [(5826,[tP 1 m0]),(5469,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5865 [(5820,[tP 1 m0]),(5469,[tP 2 (m4 0 1 1 2 2 1 3 1),tN 1 (m3 0 1 2 3 3 1)])],
  .comb 5866 [(5548,[tP 1 m0]),(5469,[tP 2 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 5867 [(5822,[tP 1 m0]),(5469,[tN 0 (m3 0 1 1 1 2 3)])],
  .comb 5868 [(5721,[tP 1 m0]),(5469,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5869 [(5823,[tP 1 m0]),(5469,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5870 [(5825,[tP 1 m0]),(5469,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 5871 [(5839,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 5872 [(5532,[tP 1 m0]),(5469,[tN 1 (m3 0 1 1 1 2 2)])],
  .comb 5873 [(5828,[tP 1 m0]),(5469,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5874 [(5831,[tP 1 m0]),(5469,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 5875 [(5833,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5876 [(5834,[tP 1 m0]),(5469,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5877 [(5835,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5878 [(5625,[tP 1 m0]),(5469,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 5879 [(5553,[tP 1 m0]),(5469,[tP 2 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 5880 [(5554,[tP 1 m0]),(5469,[tN 1 (m3 0 2 1 1 2 2)])],
  .comb 5881 [(5648,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5882 [(5551,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 5883 [(4725,[tP 1 m0]),(5469,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5884 [(5559,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 5885 [(5560,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5886 [(5562,[tP 1 m0]),(5469,[tN 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 5887 [(5657,[tP 1 m0]),(5469,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5888 [(4706,[tP 1 m0]),(5469,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5889 [(5838,[tP 1 m0]),(5469,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 5890 [(5827,[tP 1 m0]),(5469,[tN 0 (m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 5891 [(5571,[tP 1 m0]),(5469,[tN 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5892 [(5665,[tP 1 m0]),(5469,[tN 0 (m2 1 1 2 3)])],
  .comb 5893 [(5577,[tP 1 m0]),(5469,[tP 1 (m3 1 1 2 1 3 2),tN 0 (m2 2 2 3 2)])],
  .comb 5894 [(4714,[tP 1 m0]),(5469,[tP 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 5895 [(5506,[tP 1 m0]),(5469,[tN 0 (m2 1 2 2 2),tN 0 (m2 1 1 2 3)])],
  .comb 5896 [(5507,[tP 1 m0]),(5469,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 5897 [(5510,[tP 1 m0]),(5469,[tN 0 (m2 1 1 2 1)])],
  .comb 5898 [(4721,[tP 1 m0]),(5469,[tN 0 (m2 1 2 2 2),tN 0 (m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 5899 [(5698,[tP 1 m0]),(5757,[tP 1 (m2 0 1 1 1),tP 1 (m2 0 1 2 1),tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 5900 [(5607,[tP 1 m0]),(5757,[tN 0 (m1 3 1)])],
  .comb 5901 [(5313,[tP 1 m0]),(5757,[tN 0 (m2 0 1 2 1)])],
  .comb 5902 [(5314,[tP 1 m0]),(5757,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 5903 [(5207,[tP 1 m0]),(5757,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 5904 [(5212,[tP 1 m0]),(5757,[tP 1 (m1 3 2)])],
  .comb 5905 [(5322,[tP 1 m0]),(5757,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 5906 [(5320,[tP 1 m0]),(5757,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 5907 [(5709,[tP 1 m0]),(5757,[tP 1 (m2 1 1 3 2)])],
  .comb 5908 [(5710,[tP 1 m0]),(5757,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m2 0 1 1 1)])],
  .comb 5909 [(5712,[tP 1 m0]),(5757,[tP 1 (m1 3 2)])],
  .comb 5910 [(5219,[tP 1 m0]),(5757,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 5911 [(5713,[tP 1 m0]),(5757,[tP 1 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 5912 [(5718,[tP 1 m0]),(5757,[tN 0 (m1 0 1)])],
  .comb 5913 [(5719,[tP 1 m0]),(5757,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 5914 [(5603,[tP 1 m0]),(5757,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 5915 [(5725,[tP 1 m0]),(5757,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 5916 [(5337,[tP 1 m0]),(5757,[tP 1 (m1 3 1)])],
  .divGuard 5917 5916 1,
  .comb 5918 [(5756,[tP 1 m0]),(5757,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 5919 [(5755,[tP 1 m0]),(5757,[tN 0 (m3 0 2 1 2 2 2)])],
  .comb 5920 [(5727,[tP 1 m0]),(5757,[tP 1 (m1 3 1)])],
  .comb 5921 [(5339,[tP 1 m0]),(5757,[tN 0 (m2 1 2 2 1),tP 1 (m1 1 1)])],
  .comb 5922 [(5728,[tP 1 m0]),(5757,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 5923 [(5729,[tP 1 m0]),(5757,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5924 [(5733,[tP 1 m0]),(5757,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 5925 [(5344,[tP 1 m0]),(5757,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 5926 [(5343,[tP 1 m0]),(5757,[tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 5927 [(5315,[tP 1 m0]),(5757,[tN 0 (m1 3 1)])],
  .comb 5928 [(5735,[tP 1 m0]),(5757,[tP 1 (m4 0 2 1 2 2 1 3 2)])],
  .comb 5929 [(5734,[tP 1 m0]),(5757,[tP 2 (m4 0 2 1 3 2 1 3 1)])],
  .comb 5930 [(5595,[tP 1 m0]),(5757,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 5931 [(5706,[tP 1 m0]),(5757,[tP 2 (m4 0 3 1 2 2 1 3 1)])],
  .comb 5932 [(5737,[tP 1 m0]),(5757,[tP 1 (m1 2 1)])],
  .comb 5933 [(5705,[tP 1 m0]),(5757,[tP 1 (m1 0 1)])],
  .divGuard 5934 5933 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 5935 [(5249,[tP 1 m0]),(5757,[tP 1 (m2 2 1 3 1)])],
  .divGuard 5936 5935 1,
  .comb 5937 [(5741,[tP 1 m0]),(5757,[tN 1 (m3 0 2 1 1 2 1)])],
  .comb 5938 [(5736,[tP 1 m0]),(5757,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 5939 [(5715,[tP 1 m0]),(5757,[tP 2 (m3 0 2 1 3 2 2)])],
  .comb 5940 [(5717,[tP 1 m0]),(5757,[tN 1 (m3 0 3 1 2 2 2)])],
  .comb 5941 [(5749,[tP 1 m0]),(5757,[tP 1 (m2 0 1 1 1)])],
  .comb 5942 [(5748,[tP 1 m0]),(5757,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 5943 [(5356,[tP 1 m0]),(5757,[tP 1 (m3 0 1 2 1 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5944 [(5754,[tP 1 m0]),(5757,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 5945 [(5760,[tP 1 m0]),(5757,[tN 0 (m2 0 1 3 1)])],
  .comb 5946 [(5767,[tP 1 m0]),(5757,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .divGuard 5947 5946 1,
  .comb 5948 [(5768,[tP 1 m0]),(5757,[tP 1 (m2 0 1 2 1)])],
  .comb 5949 [(5366,[tP 1 m0]),(5757,[tN 0 (m3 0 1 2 1 3 1)])],
  .divGuard 5950 5949 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 5951 [(5269,[tP 1 m0]),(5757,[tP 1 (m2 0 1 2 1)])],
  .divGuard 5952 5951 1,
  .comb 5953 [(5763,[tP 1 m0]),(5757,[tP 2 (m4 0 2 1 3 2 2 3 1)])],
  .comb 5954 [(5764,[tP 1 m0]),(5757,[tP 1 (m4 0 2 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 5955 [(5766,[tP 1 m0]),(5757,[tN 0 (m1 0 1)])],
  .comb 5956 [(5765,[tP 1 m0]),(5757,[tP 2 (m4 0 3 1 2 2 2 3 1)])],
  .comb 5957 [(5769,[tP 1 m0]),(5757,[tN 0 (m4 0 2 1 2 2 2 3 2)])],
  .comb 5958 [(5770,[tP 1 m0]),(5757,[tP 1 (m4 0 2 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 5959 [(5566,[tP 1 m0]),(5757,[tP 1 (m3 0 1 1 2 2 2)])],
  .comb 5960 [(5660,[tP 1 m0]),(5757,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5961 [(5777,[tP 1 m0]),(5757,[tN 0 (m2 0 1 2 1)])],
  .comb 5962 [(5781,[tP 1 m0]),(5757,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 5963 [(5782,[tP 1 m0]),(5757,[tN 1 (m4 0 2 1 3 2 2 3 2)])],
  .comb 5964 [(5783,[tP 1 m0]),(5757,[tN 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 5965 [(5784,[tP 1 m0]),(5757,[tP 2 (m4 0 3 1 2 2 3 3 1)])],
  .comb 5966 [(5786,[tP 1 m0]),(5757,[tN 1 (m3 0 3 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 5967 [(5385,[tP 1 m0]),(5757,[tP 1 (m1 2 1),tN 0 (m1 3 1)])],
  .divGuard 5968 5967 1,
  .comb 5969 [(5386,[tP 1 m0]),(5757,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 5970 [(5388,[tP 1 m0]),(5757,[tP 1 (m2 0 1 2 1),tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 5971 [(5793,[tP 1 m0]),(5757,[tN 0 (m2 2 1 3 1)])],
  .comb 5972 [(5794,[tP 1 m0]),(5757,[tP 1 (m1 0 1)])],
  .comb 5973 [(5390,[tP 1 m0]),(5757,[tP 1 (m2 2 1 3 1)])],
  .divGuard 5974 5973 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 5975 [(5300,[tP 1 m0]),(5757,[tN 0 (m1 2 1)])],
  .divGuard 5976 5975 1,
  .comb 5977 [(5799,[tP 1 m0]),(5757,[tP 1 (m1 0 1)])],
  .divGuard 5978 5977 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 5979 [(5800,[tP 1 m0]),(5757,[tN 0 m0])],
  .divGuard 5980 5979 1,
  .comb 5981 [(5801,[tP 1 m0]),(5757,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5982 [(5802,[tP 1 m0]),(5757,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 5983 [(5803,[tP 1 m0]),(5757,[tP 1 (m3 0 2 1 1 2 3)])],
  .comb 5984 [(5806,[tP 1 m0]),(5757,[tP 1 (m2 0 1 3 1)])],
  .comb 5985 [(5399,[tP 1 m0]),(5757,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5986 [(5401,[tP 1 m0]),(5757,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 5987 [(5807,[tP 1 m0]),(5757,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1)])],
  .comb 5988 [(5964,[tP 1 m0]),(5982,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5989 [(3744,[tP 1 m0]),(5982,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5990 [(3761,[tP 1 m0]),(5982,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 5991 [(5811,[tP 1 m0]),(5982,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 5992 [(5646,[tP 1 m0]),(5982,[tP 1 (m2 1 1 2 1)])],
  .comb 5993 [(5926,[tP 1 m0]),(5982,[tN 0 (m1 1 1)])],
  .comb 5994 [(5928,[tP 1 m0]),(5982,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 5995 [(5882,[tP 1 m0]),(5982,[tN 0 (m2 2 1 3 1)])],
  .comb 5996 [(5931,[tP 1 m0]),(5982,[tP 1 (m2 0 1 1 1)])],
  .comb 5997 [(5552,[tP 1 m0]),(5982,[tN 0 (m2 0 1 2 1)])],
  .comb 5998 [(5881,[tP 1 m0]),(5982,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 5999 [(5635,[tP 1 m0]),(5981,[tN 0 (m2 1 1 2 1)])],
  .comb 6000 [(5963,[tP 1 m0]),(5981,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6001 [(3717,[tP 1 m0]),(5981,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6002 [(5925,[tP 1 m0]),(5981,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 6003 [(5913,[tP 1 m0]),(5981,[tN 0 (m1 3 1)])],
  .comb 6004 [(3736,[tP 1 m0]),(5981,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6005 [(5547,[tP 1 m0]),(5981,[tP 1 (m2 0 1 2 1)])],
  .comb 6006 [(5644,[tP 1 m0]),(5981,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 6007 [(5929,[tP 1 m0]),(5981,[tP 1 (m2 0 1 1 1)])],
  .comb 6008 [(5907,[tP 1 m0]),(5981,[tP 1 (m2 2 1 3 1)])],
  .comb 6009 [(5638,[tP 1 m0]),(5981,[tP 1 (m2 2 1 3 1)])],
  .comb 6010 [(6008,[tN 0 m0]),(6003,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .divGuard 6011 6010 3,
  .comb 6012 [(5899,[tP 1 m0]),(5911,[tN 0 (m1 0 1),tP 1 (m1 1 1)])],
  .divGuard 6013 6012 1,
  .comb 6014 [(5264,[tP 1 m0]),(3346,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .divGuard 6015 6014 2,
  .comb 6016 [(5110,[tP 1 m0]),(2515,[tP 1 (m1 1 1)])],
  .divGuard 6017 6016 2,
  .comb 6018 [(2862,[tP 1 m0]),(2725,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .divGuard 6019 6018 2,
  .comb 6020 [(4241,[tN 0 m0]),(3348,[tP 1 m0])],
  .comb 6021 [(4297,[tP 1 m0]),(6020,[tP 1 (m1 0 1)])],
  .divGuard 6022 6021 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 6023 [(5411,[tP 1 m0]),(6020,[tN 0 (m1 0 1)])],
  .comb 6024 [(6023,[tN 0 m0]),(6022,[tN 0 (m1 1 1)])],
  .divGuard 6025 6024 0,
  .comb 6026 [(6019,[tN 0 m0]),(6022,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .divGuard 6027 6026 0,
  .comb 6028 [(5908,[tP 1 m0]),(5914,[tP 1 m0])],
  .comb 6029 [(5848,[tP 1 m0]),(5851,[tN 0 (m1 0 1)])],
  .divGuard 6030 6029 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 6031 [(5517,[tP 1 m0]),(5527,[tN 0 m0])],
  .comb 6032 [(5893,[tP 1 m0]),(5527,[tN 0 (m2 2 1 3 1)])],
  .comb 6033 [(6032,[tP 1 m0]),(6031,[tN 0 (m2 2 1 3 1)])],
  .comb 6034 [(5873,[tN 0 m0]),(2773,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 6035 [(3703,[tN 0 m0]),(2773,[tP 1 (m2 2 1 3 1)])],
  .comb 6036 [(3734,[tN 0 m0]),(2773,[tP 1 (m2 1 1 3 1)])],
  .comb 6037 [(5894,[tN 0 m0]),(2773,[tP 1 (m2 0 1 2 1)])],
  .comb 6038 [(3533,[tN 0 m0]),(2773,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 6039 [(2898,[tN 0 m0]),(2773,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6040 [(4580,[tN 0 m0]),(2773,[tN 0 (m2 1 1 2 1)])],
  .comb 6041 [(4569,[tN 0 m0]),(2773,[tN 0 (m2 0 1 1 1)])],
  .comb 6042 [(3537,[tN 0 m0]),(2773,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 6043 [(5778,[tN 0 m0]),(2773,[tN 0 (m1 2 1)])],
  .comb 6044 [(5570,[tN 0 m0]),(2773,[tP 1 (m1 0 1)])],
  .comb 6045 [(5991,[tN 0 m0]),(3168,[tP 1 (m2 0 1 3 1)])],
  .comb 6046 [(3687,[tN 0 m0]),(3168,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 6047 [(5861,[tN 0 m0]),(3168,[tP 1 (m2 0 1 2 1)])],
  .comb 6048 [(3791,[tN 0 m0]),(3168,[tP 1 (m2 1 1 2 1)])],
  .comb 6049 [(5841,[tN 0 m0]),(3168,[tN 0 (m1 2 1)])],
  .comb 6050 [(6001,[tN 0 m0]),(3168,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 6051 [(3853,[tN 0 m0]),(3168,[tP 1 (m2 0 1 1 1)])],
  .comb 6052 [(6038,[tN 0 m0]),(3168,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6053 [(3297,[tN 0 m0]),(3168,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6054 [(3541,[tN 0 m0]),(3168,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 6055 [(5775,[tN 0 m0]),(3168,[tP 1 (m1 3 1)])],
  .comb 6056 [(5569,[tN 0 m0]),(3168,[tP 1 (m1 0 1)])],
  .comb 6057 [(5989,[tN 0 m0]),(2966,[tN 0 (m2 0 1 3 1)])],
  .comb 6058 [(5631,[tN 0 m0]),(2966,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 6059 [(5681,[tN 0 m0]),(2966,[tP 1 (m2 1 1 2 1)])],
  .comb 6060 [(3823,[tN 0 m0]),(2966,[tP 1 (m2 0 1 2 1)])],
  .comb 6061 [(5817,[tN 0 m0]),(2966,[tP 1 (m2 1 1 3 1)])],
  .comb 6062 [(3840,[tN 0 m0]),(2966,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 6063 [(3532,[tN 0 m0]),(2966,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6064 [(5130,[tN 0 m0]),(2966,[tP 1 (m1 2 1)])],
  .comb 6065 [(6053,[tN 0 m0]),(2966,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6066 [(5771,[tN 0 m0]),(2966,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 6067 [(3298,[tN 0 m0]),(2966,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6068 [(5317,[tN 0 m0]),(2966,[tN 0 (m1 0 1)])],
  .comb 6069 [(5776,[tN 0 m0]),(2966,[tP 1 (m1 3 1)])],
  .comb 6070 [(5887,[tN 0 m0]),(2966,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 6071 [(5686,[tN 0 m0]),(2965,[tP 1 (m2 1 1 3 1)])],
  .comb 6072 [(5785,[tN 0 m0]),(2965,[tN 0 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 6073 [(5860,[tN 0 m0]),(2965,[tP 1 (m2 0 1 2 1)])],
  .comb 6074 [(5680,[tN 0 m0]),(2965,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 6075 [(6033,[tN 0 m0]),(2965,[tP 1 (m1 3 2)])],
  .comb 6076 [(3852,[tN 0 m0]),(2965,[tN 0 (m2 0 1 1 1)])],
  .comb 6077 [(6039,[tN 0 m0]),(2965,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6078 [(3534,[tN 0 m0]),(2965,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 6079 [(5609,[tN 0 m0]),(2965,[tP 1 (m1 1 1)])],
  .comb 6080 [(5563,[tN 0 m0]),(2965,[tP 1 (m1 3 1)])],
  .comb 6081 [(5772,[tN 0 m0]),(2965,[tN 0 (m1 2 1)])],
  .comb 6082 [(5515,[tN 0 m0]),(2965,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 6083 [(5871,[tN 0 m0]),(2965,[tN 0 (m2 0 1 3 1)])],
  .comb 6084 [(3765,[tP 1 m0]),(2559,[tN 0 (m2 0 1 3 1)])],
  .comb 6085 [(5632,[tP 1 m0]),(2559,[tN 0 (m2 2 1 3 1)])],
  .comb 6086 [(4567,[tP 1 m0]),(2559,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 6087 [(5773,[tP 1 m0]),(2559,[tP 1 (m1 2 1)])],
  .comb 6088 [(5844,[tP 1 m0]),(2559,[tP 1 (m1 1 1)])],
  .comb 6089 [(4433,[tP 1 m0]),(2559,[tN 0 (m1 0 1)])],
  .comb 6090 [(6063,[tP 1 m0]),(2559,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 6091 [(3536,[tP 1 m0]),(2559,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6092 [(5687,[tP 1 m0]),(2559,[tN 0 (m2 1 1 3 1)])],
  .comb 6093 [(5892,[tP 1 m0]),(2559,[tN 0 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 6094 [(4588,[tP 1 m0]),(2559,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 6095 [(5787,[tP 1 m0]),(2559,[tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 6096 [(5482,[tP 1 m0]),(2559,[tN 0 (m1 2 2)])],
  .comb 6097 [(5966,[tN 0 m0]),(3169,[tN 0 (m1 0 2),tN 0 (m2 0 1 1 1)])],
  .comb 6098 [(5990,[tN 0 m0]),(3169,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 6099 [(4590,[tN 0 m0]),(3169,[tP 1 (m2 0 1 2 1)])],
  .comb 6100 [(4688,[tN 0 m0]),(3169,[tP 1 (m1 0 2)])],
  .comb 6101 [(3704,[tN 0 m0]),(3169,[tN 0 (m2 2 1 3 1)])],
  .comb 6102 [(6090,[tN 0 m0]),(3169,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 6103 [(6052,[tN 0 m0]),(3169,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6104 [(6004,[tN 0 m0]),(3169,[tP 1 (m2 1 1 3 1)])],
  .comb 6105 [(4582,[tN 0 m0]),(3169,[tN 0 (m2 1 1 2 1)])],
  .comb 6106 [(5703,[tN 0 m0]),(3169,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 6107 [(5959,[tN 0 m0]),(3169,[tP 1 (m1 1 1)])],
  .comb 6108 [(5960,[tN 0 m0]),(3169,[tP 1 (m1 0 1)])],
  .comb 6109 [(4491,[tN 0 m0]),(3169,[tN 0 (m1 2 1)])],
  .comb 6110 [(3301,[tN 0 m0]),(3169,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 6111 [(5312,[tP 1 m0]),(3417,[tN 0 (m1 3 1)])],
  .comb 6112 [(4432,[tP 1 m0]),(3417,[tN 0 (m1 2 1)])],
  .comb 6113 [(5702,[tP 1 m0]),(3417,[tN 0 (m2 1 1 3 1)])],
  .comb 6114 [(5405,[tP 1 m0]),(3417,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 6115 [(6106,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6116 [(6068,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6117 [(6089,[tP 1 m0]),(3417,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6118 [(5704,[tP 1 m0]),(3417,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 6119 [(5845,[tP 1 m0]),(3417,[tN 0 (m2 0 1 2 1)])],
  .comb 6120 [(4331,[tP 1 m0]),(3417,[tN 0 (m1 0 1)])],
  .comb 6121 [(5613,[tP 1 m0]),(3417,[tN 0 (m2 0 1 1 1)])],
  .comb 6122 [(5520,[tP 1 m0]),(3417,[tN 0 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 6123 [(3449,[tP 1 m0]),(3417,[tN 0 (m2 2 1 3 1)])],
  .comb 6124 [(3450,[tP 1 m0]),(3417,[tP 1 (m2 2 1 3 1)])],
  .comb 6125 [(6062,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 6126 [(6050,[tP 1 m0]),(3417,[tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 6127 [(6051,[tP 1 m0]),(3417,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 6128 [(6104,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 6129 [(6041,[tP 1 m0]),(3417,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 6130 [(6086,[tP 1 m0]),(3417,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 6131 [(6040,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 6132 [(5633,[tP 1 m0]),(3417,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6133 [(5678,[tP 1 m0]),(3417,[tN 0 (m2 1 2 2 1)])],
  .comb 6134 [(5643,[tP 1 m0]),(3417,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 6135 [(5869,[tP 1 m0]),(3417,[tN 0 (m2 0 2 2 1)])],
  .comb 6136 [(6057,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 6137 [(6098,[tP 1 m0]),(3417,[tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6138 [(6094,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 6139 [(5747,[tP 1 m0]),(3417,[tN 0 (m2 1 2 3 1)])],
  .comb 6140 [(5876,[tP 1 m0]),(3417,[tP 1 (m2 0 2 3 1)])],
  .comb 6141 [(5359,[tP 1 m0]),(3417,[tP 1 (m1 3 2)])],
  .comb 6142 [(5753,[tP 1 m0]),(3417,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 6143 [(4466,[tP 1 m0]),(3417,[tN 0 (m1 2 2)])],
  .comb 6144 [(5944,[tP 1 m0]),(3417,[tN 0 (m2 0 1 2 1)])],
  .comb 6145 [(3496,[tP 1 m0]),(3417,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6146 [(3497,[tP 1 m0]),(3417,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 6147 [(3264,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6148 [(2867,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6149 [(6060,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6150 [(6084,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 6151 [(6048,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6152 [(6036,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6153 [(6101,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6154 [(6076,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 6155 [(3843,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6156 [(3781,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6157 [(3858,[tP 1 m0]),(3417,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6158 [(3801,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 6159 [(3745,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6160 [(3804,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6161 [(3715,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6162 [(3820,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 6163 [(3732,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6164 [(3762,[tP 1 m0]),(3417,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6165 [(6107,[tP 1 m0]),(3417,[tP 1 (m2 0 1 1 2)])],
  .comb 6166 [(6108,[tP 1 m0]),(3417,[tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 6167 [(3526,[tP 1 m0]),(3417,[tP 1 (m2 2 1 3 2)])],
  .comb 6168 [(5468,[tP 1 m0]),(3417,[tP 1 (m2 2 2 3 1)])],
  .comb 6169 [(3528,[tP 1 m0]),(3417,[tN 0 (m2 2 1 3 2)])],
  .comb 6170 [(5888,[tP 1 m0]),(3417,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 6171 [(3530,[tP 1 m0]),(3417,[tP 1 (m2 2 1 3 1)])],
  .comb 6172 [(3293,[tP 1 m0]),(3417,[tP 1 (m2 0 1 3 1)])],
  .comb 6173 [(3294,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6174 [(2893,[tP 1 m0]),(3417,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 6175 [(2894,[tP 1 m0]),(3417,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6176 [(3531,[tP 1 m0]),(3417,[tN 0 (m2 2 1 3 1)])],
  .comb 6177 [(6103,[tP 1 m0]),(3417,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6178 [(6102,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 6179 [(6078,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6180 [(6067,[tP 1 m0]),(3417,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6181 [(6091,[tP 1 m0]),(3417,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6182 [(6042,[tP 1 m0]),(3417,[tN 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 6183 [(6110,[tP 1 m0]),(3417,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 6184 [(6054,[tP 1 m0]),(3417,[tN 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 6185 [(6097,[tP 1 m0]),(3417,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])],
  .comb 6186 [(6100,[tP 1 m0]),(3417,[tP 1 (m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 6187 [(5792,[tP 1 m0]),(3417,[tN 0 m0])],
  .comb 6188 [(6167,[tN 0 m0]),(6123,[tN 0 (m1 3 1)])],
  .divGuard 6189 6188 1,
  .comb 6190 [(6168,[tN 0 m0]),(6123,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .divGuard 6191 6190 1,
  .comb 6192 [(6176,[tN 0 m0]),(6123,[tP 1 m0])],
  .comb 6193 [(6143,[tN 0 m0]),(6112,[tP 1 (m1 2 1)])],
  .divGuard 6194 6193 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 6195 [(4417,[tP 1 m0]),(6194,[tN 0 m0])],
  .comb 6196 [(6017,[tP 1 m0]),(6195,[tP 1 m0])],
  .comb 6197 [(5608,[tP 1 m0]),(2792,[tP 1 (m1 3 1)])],
  .comb 6198 [(5700,[tP 1 m0]),(2792,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 6199 [(6115,[tP 1 m0]),(2792,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6200 [(6082,[tP 1 m0]),(2792,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6201 [(5843,[tP 1 m0]),(2792,[tN 0 (m1 2 2)])],
  .comb 6202 [(5494,[tP 1 m0]),(2792,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 6203 [(6116,[tP 1 m0]),(2792,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 6204 [(6117,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6205 [(5903,[tP 1 m0]),(2792,[tP 1 (m2 2 1 3 1)])],
  .comb 6206 [(5134,[tP 1 m0]),(2792,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 6207 [(5904,[tP 1 m0]),(2792,[tN 0 (m2 2 1 3 1)])],
  .comb 6208 [(5139,[tP 1 m0]),(2792,[tP 1 (m1 2 2)])],
  .comb 6209 [(5325,[tP 1 m0]),(2792,[tP 1 (m2 0 1 2 1)])],
  .comb 6210 [(5910,[tP 1 m0]),(2792,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 6211 [(6124,[tP 1 m0]),(2792,[tP 1 (m2 0 1 3 1)])],
  .comb 6212 [(2818,[tP 1 m0]),(2792,[tN 0 (m2 0 1 1 1)])],
  .comb 6213 [(5152,[tP 1 m0]),(2792,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6214 [(6073,[tP 1 m0]),(2792,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 6215 [(6125,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 6216 [(6126,[tP 1 m0]),(2792,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6217 [(6127,[tP 1 m0]),(2792,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 6218 [(6128,[tP 1 m0]),(2792,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 6219 [(6130,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 6220 [(5437,[tP 1 m0]),(2792,[tN 0 (m2 2 2 3 1)])],
  .comb 6221 [(5864,[tP 1 m0]),(2792,[tN 0 (m2 0 1 2 2)])],
  .comb 6222 [(5639,[tP 1 m0]),(2792,[tN 0 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 6223 [(5939,[tP 1 m0]),(2792,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6224 [(6083,[tP 1 m0]),(2792,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 6225 [(6136,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 6226 [(6137,[tP 1 m0]),(2792,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 6227 [(6138,[tP 1 m0]),(2792,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 6228 [(5647,[tP 1 m0]),(2792,[tP 1 (m2 0 1 2 2)])],
  .comb 6229 [(5875,[tP 1 m0]),(2792,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6230 [(5176,[tP 1 m0]),(2792,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 6231 [(6141,[tP 1 m0]),(2792,[tP 1 (m2 1 1 3 1)])],
  .comb 6232 [(6142,[tP 1 m0]),(2792,[tP 1 (m1 0 2)])],
  .comb 6233 [(6144,[tP 1 m0]),(2792,[tN 0 (m2 0 1 1 1)])],
  .comb 6234 [(6145,[tP 1 m0]),(2792,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 6235 [(6146,[tP 1 m0]),(2792,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6236 [(6147,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6237 [(6148,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6238 [(6150,[tP 1 m0]),(2792,[tN 0 (m3 0 1 1 2 2 1),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 6239 [(6151,[tP 1 m0]),(2792,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 6240 [(6152,[tP 1 m0]),(2792,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6241 [(6153,[tP 1 m0]),(2792,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6242 [(6154,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk13 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step13_ok : checkStepChunk bank (deg3Guards 1) stepChunk13 = true := by
  unfold stepChunk13 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
