module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step3_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step3_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step3_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step3_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step3_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step3_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step3_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step3_sub0 : List BankStep := [
  .comb 1843 [(1333,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 1844 [(1013,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 1 3 1)])],
  .comb 1845 [(1014,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 1)])],
  .comb 1846 [(1692,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 1 2 2 3 2),_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub0 = true := by decide +kernel

def _p_Chart1_Step3_sub1 : List BankStep := [
  .comb 1847 [(1568,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 1848 [(822,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0])],
  .comb 1849 [(1424,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 1850 [(857,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub1 = true := by decide +kernel

def _p_Chart1_Step3_sub2 : List BankStep := [
  .comb 1851 [(1038,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 1852 [(879,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 1853 [(883,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 1854 [(1774,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub2 = true := by decide +kernel

def _p_Chart1_Step3_sub3 : List BankStep := [
  .comb 1855 [(1778,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1856 [(1049,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1)])],
  .comb 1857 [(1782,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 1858 [(1053,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub3 = true := by decide +kernel

def _p_Chart1_Step3_sub4 : List BankStep := [
  .comb 1859 [(1121,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 2)])],
  .comb 1860 [(1727,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 2)])],
  .comb 1861 [(1668,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(652,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 2)])],
  .comb 1862 [(1669,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub4 = true := by decide +kernel

def _p_Chart1_Step3_sub5 : List BankStep := [
  .comb 1863 [(945,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1864 [(1542,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 2)])],
  .comb 1865 [(1543,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 1866 [(1674,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub5 = true := by decide +kernel

def _p_Chart1_Step3_sub6 : List BankStep := [
  .comb 1867 [(354,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 3 2)])],
  .comb 1868 [(361,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 2)])],
  .comb 1869 [(1266,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 3 2)])],
  .comb 1870 [(1836,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub6 = true := by decide +kernel

def _p_Chart1_Step3_sub7 : List BankStep := [
  .comb 1871 [(985,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 1872 [(1553,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 1873 [(1837,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1)])],
  .comb 1874 [(1286,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 2 2 1 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub7 = true := by decide +kernel

def _p_Chart1_Step3_sub8 : List BankStep := [
  .comb 1875 [(1002,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 1876 [(1314,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 2)])],
  .comb 1877 [(1814,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 1878 [(1842,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub8 = true := by decide +kernel

def _p_Chart1_Step3_sub9 : List BankStep := [
  .comb 1879 [(1843,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 2 1)])],
  .comb 1880 [(1011,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 1881 [(1012,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 1 3 1)])],
  .comb 1882 [(1628,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub9 = true := by decide +kernel

def _p_Chart1_Step3_sub10 : List BankStep := [
  .comb 1883 [(1848,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])],
  .comb 1884 [(1573,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 3 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 2 2 1)])],
  .comb 1885 [(1421,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1886 [(1037,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub10 = true := by decide +kernel

def _p_Chart1_Step3_sub11 : List BankStep := [
  .comb 1887 [(878,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 1888 [(886,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 1889 [(1775,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1890 [(1822,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub11 = true := by decide +kernel

def _p_Chart1_Step3_sub12 : List BankStep := [
  .comb 1891 [(1780,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 1892 [(894,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 3 1)])],
  .comb 1893 [(1794,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 3 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 3 2)])],
  .comb 1894 [(924,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub12 = true := by decide +kernel

def _p_Chart1_Step3_sub13 : List BankStep := [
  .comb 1895 [(1606,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(654,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 2)])],
  .comb 1896 [(1608,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 1897 [(1541,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1898 [(943,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub13 = true := by decide +kernel

def _p_Chart1_Step3_sub14 : List BankStep := [
  .comb 1899 [(955,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 1900 [(1614,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 1901 [(1259,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 2)])],
  .comb 1902 [(1550,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub14 = true := by decide +kernel

def _p_Chart1_Step3_sub15 : List BankStep := [
  .comb 1903 [(1869,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 3 2)])],
  .comb 1904 [(1835,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 1905 [(1278,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 2 3 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 3)])],
  .comb 1906 [(1876,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub15 = true := by decide +kernel

def _p_Chart1_Step3_sub16 : List BankStep := [
  .comb 1907 [(1877,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 2)])],
  .comb 1908 [(1840,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 2)])],
  .comb 1909 [(1841,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1910 [(1846,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub16 = true := by decide +kernel

def _p_Chart1_Step3_sub17 : List BankStep := [
  .comb 1911 [(1882,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 2 2 3 1),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 2)])],
  .comb 1912 [(1847,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 2 2 1),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m3 0 1 1 3 2 1),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m3 0 1 1 2 2 2)])],
  .comb 1913 [(1819,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 2 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 2 1 3 2)])],
  .comb 1914 [(1575,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub17 = true := by decide +kernel

def _p_Chart1_Step3_sub18 : List BankStep := [
  .comb 1915 [(1850,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 1)])],
  .comb 1916 [(880,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 1917 [(882,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 1)])],
  .divGuard 1918 1917 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub18 = true := by decide +kernel

def _p_Chart1_Step3_sub19 : List BankStep := [
  .comb 1919 [(885,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 1920 [(1776,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 1921 [(1781,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1922 [(1783,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub19 = true := by decide +kernel

def _p_Chart1_Step3_sub20 : List BankStep := [
  .comb 1923 [(1892,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 2)])],
  .comb 1924 [(1603,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(656,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 1 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 1925 [(1729,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 2)])],
  .comb 1926 [(1610,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub20 = true := by decide +kernel

def _p_Chart1_Step3_sub21 : List BankStep := [
  .comb 1927 [(950,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1928 [(1733,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 1929 [(967,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 1930 [(358,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub21 = true := by decide +kernel

def _p_Chart1_Step3_sub22 : List BankStep := [
  .comb 1931 [(976,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 1932 [(370,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 2 1)])],
  .comb 1933 [(1618,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 1934 [(1270,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub22 = true := by decide +kernel

def _p_Chart1_Step3_sub23 : List BankStep := [
  .comb 1935 [(1871,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 1936 [(989,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1937 [(1807,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1)])],
  .comb 1938 [(1811,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub23 = true := by decide +kernel

def _p_Chart1_Step3_sub24 : List BankStep := [
  .comb 1939 [(1281,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 1940 [(1003,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 2)])],
  .comb 1941 [(1004,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 2)])],
  .comb 1942 [(1908,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub24 = true := by decide +kernel

def _p_Chart1_Step3_sub25 : List BankStep := [
  .comb 1943 [(1815,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 1 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 3)])],
  .comb 1944 [(1816,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 1945 [(1330,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 2 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 1)])],
  .comb 1946 [(1753,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 1 3 2),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m3 1 1 2 2 3 2),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub25 = true := by decide +kernel

def _p_Chart1_Step3_sub26 : List BankStep := [
  .comb 1947 [(1019,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 3 1)])],
  .comb 1948 [(798,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0])],
  .comb 1949 [(1629,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 2 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 3 2 1)])],
  .comb 1950 [(1914,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub26 = true := by decide +kernel

def _p_Chart1_Step3_sub27 : List BankStep := [
  .comb 1951 [(1425,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 2 1 1 2 1 3 1)])],
  .comb 1952 [(859,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 1)])],
  .comb 1953 [(890,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 1954 [(1855,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub27 = true := by decide +kernel

def _p_Chart1_Step3_sub28 : List BankStep := [
  .comb 1955 [(891,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 1956 [(1711,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 1957 [(1057,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 1958 [(1825,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub28 = true := by decide +kernel

def _p_Chart1_Step3_sub29 : List BankStep := [
  .comb 1959 [(1798,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 2)])],
  .comb 1960 [(1667,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(658,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 2)])],
  .comb 1961 [(1800,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 2)])],
  .comb 1962 [(948,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub29 = true := by decide +kernel

def _p_Chart1_Step3_sub30 : List BankStep := [
  .comb 1963 [(1802,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 1964 [(1732,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 1965 [(355,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 2 1 3 2)])],
  .comb 1966 [(1742,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub30 = true := by decide +kernel

def _p_Chart1_Step3_sub31 : List BankStep := [
  .comb 1967 [(983,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 1968 [(380,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 2)])],
  .comb 1969 [(384,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 2)])],
  .comb 1970 [(1556,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub31 = true := by decide +kernel

def _p_Chart1_Step3_sub32 : List BankStep := [
  .comb 1971 [(390,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1)])],
  .comb 1972 [(1558,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 1973 [(1810,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 1974 [(996,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub32 = true := by decide +kernel

def _p_Chart1_Step3_sub33 : List BankStep := [
  .comb 1975 [(1288,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 3 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 3 2)])],
  .comb 1976 [(1813,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 3 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 2 3 2)])],
  .comb 1977 [(1906,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 1978 [(1321,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub33 = true := by decide +kernel

def _p_Chart1_Step3_sub34 : List BankStep := [
  .comb 1979 [(1006,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1)])],
  .comb 1980 [(1944,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 1)])],
  .comb 1981 [(1021,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 1982 [(1023,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub34 = true := by decide +kernel

def _p_Chart1_Step3_sub35 : List BankStep := [
  .comb 1983 [(816,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0])],
  .comb 1984 [(828,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 1985 [(1027,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 1)])],
  .comb 1986 [(834,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub35 = true := by decide +kernel

def _p_Chart1_Step3_sub36 : List BankStep := [
  .comb 1987 [(837,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0])],
  .comb 1988 [(1029,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 1989 [(1030,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 2)])],
  .comb 1990 [(1031,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub36 = true := by decide +kernel

def _p_Chart1_Step3_sub37 : List BankStep := [
  .comb 1991 [(1032,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 1992 [(1033,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 1 1)])],
  .comb 1993 [(1696,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 1994 [(1422,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub37 = true := by decide +kernel

def _p_Chart1_Step3_sub38 : List BankStep := [
  .comb 1995 [(1039,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 1996 [(1040,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 1997 [(1044,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 1998 [(1045,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub38 = true := by decide +kernel

def _p_Chart1_Step3_sub39 : List BankStep := [
  .comb 1999 [(1646,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2000 [(1922,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2001 [(897,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2002 [(1656,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub39 = true := by decide +kernel

def _p_Chart1_Step3_sub40 : List BankStep := [
  .comb 2003 [(1059,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 3 1)])],
  .comb 2004 [(1061,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2005 [(903,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 2)])],
  .comb 2006 [(1065,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub40 = true := by decide +kernel

def _p_Chart1_Step3_sub41 : List BankStep := [
  .comb 2007 [(907,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 1 1)])],
  .comb 2008 [(1724,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 2 1 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 3)])],
  .comb 2009 [(1826,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2010 [(154,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub41 = true := by decide +kernel

def _p_Chart1_Step3_sub42 : List BankStep := [
  .comb 2011 [(155,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 2)])],
  .comb 2012 [(156,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2013 [(157,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2014 [(158,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub42 = true := by decide +kernel

def _p_Chart1_Step3_sub43 : List BankStep := [
  .comb 2015 [(159,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2016 [(934,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 2)])],
  .comb 2017 [(935,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 0 2)])],
  .comb 2018 [(1174,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub43 = true := by decide +kernel

def _p_Chart1_Step3_sub44 : List BankStep := [
  .comb 2019 [(1201,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2020 [(1827,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(670,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 2)])],
  .comb 2021 [(323,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 3)])],
  .comb 2022 [(1862,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub44 = true := by decide +kernel

def _p_Chart1_Step3_sub45 : List BankStep := [
  .comb 2023 [(946,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2024 [(1864,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2025 [(1865,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 2 1)])],
  .comb 2026 [(1675,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub45 = true := by decide +kernel

def _p_Chart1_Step3_sub46 : List BankStep := [
  .comb 2027 [(353,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 2)])],
  .comb 2028 [(1681,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 2 3 2)])],
  .comb 2029 [(1967,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2030 [(379,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub46 = true := by decide +kernel

def _p_Chart1_Step3_sub47 : List BankStep := [
  .comb 2031 [(1935,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2032 [(986,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2033 [(1554,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2034 [(1969,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub47 = true := by decide +kernel

def _p_Chart1_Step3_sub48 : List BankStep := [
  .comb 2035 [(1555,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 1)])],
  .comb 2036 [(1936,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2037 [(990,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2038 [(387,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub48 = true := by decide +kernel

def _p_Chart1_Step3_sub49 : List BankStep := [
  .comb 2039 [(1282,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 2)])],
  .comb 2040 [(1976,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2041 [(1977,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 3 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 2 3 2)])],
  .comb 2042 [(1005,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub49 = true := by decide +kernel

def _p_Chart1_Step3_sub50 : List BankStep := [
  .comb 2043 [(1319,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 2044 [(1007,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1)])],
  .comb 2045 [(1879,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 2)])],
  .comb 2046 [(1020,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub50 = true := by decide +kernel

def _p_Chart1_Step3_sub51 : List BankStep := [
  .comb 2047 [(1022,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 3 1)])],
  .comb 2048 [(1983,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2049 [(1026,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2050 [(1985,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub51 = true := by decide +kernel

def _p_Chart1_Step3_sub52 : List BankStep := [
  .comb 2051 [(825,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0])],
  .comb 2052 [(1984,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0])],
  .comb 2053 [(1028,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 0 1)])],
  .comb 2054 [(1988,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub52 = true := by decide +kernel

def _p_Chart1_Step3_sub53 : List BankStep := [
  .comb 2055 [(1989,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 0 1)])],
  .comb 2056 [(1884,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 3 1 1 2 1),_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 2 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 2 2)])],
  .comb 2057 [(1764,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2058 [(1419,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub53 = true := by decide +kernel

def _p_Chart1_Step3_sub54 : List BankStep := [
  .comb 2059 [(861,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 1)])],
  .comb 2060 [(862,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2061 [(1041,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2062 [(266,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub54 = true := by decide +kernel

def _p_Chart1_Step3_sub55 : List BankStep := [
  .comb 2063 [(267,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2064 [(1046,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2065 [(1647,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 2066 [(1712,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub55 = true := by decide +kernel

def _p_Chart1_Step3_sub56 : List BankStep := [
  .comb 2067 [(2005,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 3 1)])],
  .comb 2068 [(919,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2069 [(921,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2070 [(929,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub56 = true := by decide +kernel

def _p_Chart1_Step3_sub57 : List BankStep := [
  .comb 2071 [(153,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2072 [(2010,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2073 [(2011,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2074 [(2012,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub57 = true := by decide +kernel

def _p_Chart1_Step3_sub58 : List BankStep := [
  .comb 2075 [(2013,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 2)])],
  .comb 2076 [(1178,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2077 [(1895,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0]),(672,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 2)])],
  .comb 2078 [(1828,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub58 = true := by decide +kernel

def _p_Chart1_Step3_sub59 : List BankStep := [
  .comb 2079 [(1829,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2080 [(952,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2081 [(1679,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2082 [(1257,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub59 = true := by decide +kernel

def _p_Chart1_Step3_sub60 : List BankStep := [
  .comb 2083 [(1682,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 2 3 1)])],
  .comb 2084 [(1619,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2085 [(1621,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2086 [(1274,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub60 = true := by decide +kernel

def _p_Chart1_Step3_sub61 : List BankStep := [
  .comb 2087 [(1276,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])],
  .comb 2088 [(1838,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2089 [(1973,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2090 [(1277,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub61 = true := by decide +kernel

def _p_Chart1_Step3_sub62 : List BankStep := [
  .comb 2091 [(997,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2092 [(1284,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 3)])],
  .comb 2093 [(2043,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2094 [(1945,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub62 = true := by decide +kernel

def _p_Chart1_Step3_sub63 : List BankStep := [
  .comb 2095 [(1909,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 2)])],
  .comb 2096 [(1878,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2097 [(1760,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2098 [(1910,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 2 3 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub63 = true := by decide +kernel

def _p_Chart1_Step3_sub64 : List BankStep := [
  .comb 2099 [(1034,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 2 1)])],
  .comb 2100 [(1427,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 2 3 1)])],
  .comb 2101 [(863,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 2102 [(864,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub64 = true := by decide +kernel

def _p_Chart1_Step3_sub65 : List BankStep := [
  .comb 2103 [(1047,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2104 [(2065,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2105 [(1714,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2106 [(1595,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub65 = true := by decide +kernel

def _p_Chart1_Step3_sub66 : List BankStep := [
  .comb 2107 [(913,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 1 1)])],
  .divGuard 2108 2107 0,
  .comb 2109 [(914,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2110 [(916,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub66 = true := by decide +kernel

def _p_Chart1_Step3_sub67 : List BankStep := [
  .comb 2111 [(1795,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 3 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 2)])],
  .comb 2112 [(918,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 2)])],
  .comb 2113 [(926,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])],
  .comb 2114 [(1860,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub67 = true := by decide +kernel

def _p_Chart1_Step3_sub68 : List BankStep := [
  .comb 2115 [(936,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 2116 [(1861,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(686,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2117 [(2021,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 2 1)])],
  .comb 2118 [(1730,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub68 = true := by decide +kernel

def _p_Chart1_Step3_sub69 : List BankStep := [
  .comb 2119 [(1671,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2120 [(951,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2121 [(1734,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2122 [(1678,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub69 = true := by decide +kernel

def _p_Chart1_Step3_sub70 : List BankStep := [
  .comb 2123 [(977,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2124 [(980,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2125 [(1271,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 3 2)])],
  .comb 2126 [(2032,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub70 = true := by decide +kernel

def _p_Chart1_Step3_sub71 : List BankStep := [
  .comb 2127 [(1273,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 1 1)])],
  .comb 2128 [(2038,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 2 3 1)])],
  .comb 2129 [(2037,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2130 [(1971,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub71 = true := by decide +kernel

def _p_Chart1_Step3_sub72 : List BankStep := [
  .comb 2131 [(1974,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2132 [(1283,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 3 2 1)])],
  .comb 2133 [(2093,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 3)])],
  .comb 2134 [(1978,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub72 = true := by decide +kernel

def _p_Chart1_Step3_sub73 : List BankStep := [
  .comb 2135 [(1980,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2136 [(1008,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 2)])],
  .comb 2137 [(1009,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 2)])],
  .comb 2138 [(2045,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub73 = true := by decide +kernel

def _p_Chart1_Step3_sub74 : List BankStep := [
  .comb 2139 [(2097,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 2 2 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 3 3 1)])],
  .comb 2140 [(1694,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2141 [(1024,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 2 1)])],
  .comb 2142 [(1025,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub74 = true := by decide +kernel

def _p_Chart1_Step3_sub75 : List BankStep := [
  .comb 2143 [(2051,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 2)])],
  .comb 2144 [(2049,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 3 1)])],
  .comb 2145 [(2056,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2146 [(1986,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub75 = true := by decide +kernel

def _p_Chart1_Step3_sub76 : List BankStep := [
  .comb 2147 [(1987,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 2)])],
  .comb 2148 [(2053,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2149 [(1990,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 3 1)])],
  .comb 2150 [(1991,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub76 = true := by decide +kernel

def _p_Chart1_Step3_sub77 : List BankStep := [
  .comb 2151 [(1992,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 2)])],
  .comb 2152 [(2057,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 1 3 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 3 3 1),_p_Chart1_Step3_tN 1 (_p_Chart1_Step3_m3 1 1 2 2 3 2)])],
  .comb 2153 [(1993,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 1 1 2 3 2)])],
  .comb 2154 [(1426,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 2 2),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub77 = true := by decide +kernel

def _p_Chart1_Step3_sub78 : List BankStep := [
  .comb 2155 [(1431,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2156 [(2059,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 1)])],
  .comb 2157 [(2060,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2158 [(1042,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub78 = true := by decide +kernel

def _p_Chart1_Step3_sub79 : List BankStep := [
  .comb 2159 [(1043,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2160 [(2064,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 3 1)])],
  .comb 2161 [(1857,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 2162 [(1651,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub79 = true := by decide +kernel

def _p_Chart1_Step3_sub80 : List BankStep := [
  .comb 2163 [(1051,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 1)])],
  .comb 2164 [(1956,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2165 [(899,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 1)])],
  .divGuard 2166 2165 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub80 = true := by decide +kernel

def _p_Chart1_Step3_sub81 : List BankStep := [
  .comb 2167 [(900,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2168 [(901,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2169 [(1063,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2170 [(2007,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub81 = true := by decide +kernel

def _p_Chart1_Step3_sub82 : List BankStep := [
  .comb 2171 [(931,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 2 1)])],
  .comb 2172 [(933,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 2 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2173 [(1797,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 2)])],
  .comb 2174 [(2071,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub82 = true := by decide +kernel

def _p_Chart1_Step3_sub83 : List BankStep := [
  .comb 2175 [(2014,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1)])],
  .comb 2176 [(2015,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1)])],
  .comb 2177 [(1726,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 2 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 2 3 2)])],
  .comb 2178 [(2016,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub83 = true := by decide +kernel

def _p_Chart1_Step3_sub84 : List BankStep := [
  .comb 2179 [(2017,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(668,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2180 [(1925,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2181 [(1926,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 2 3 1)])],
  .comb 2182 [(953,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub84 = true := by decide +kernel

def _p_Chart1_Step3_sub85 : List BankStep := [
  .comb 2183 [(1735,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2184 [(357,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 2 2 3 1)])],
  .comb 2185 [(1743,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 2 2 3 1)])],
  .comb 2186 [(1620,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub85 = true := by decide +kernel

def _p_Chart1_Step3_sub86 : List BankStep := [
  .comb 2187 [(1622,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 2 1 3 1)])],
  .comb 2188 [(2036,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2189 [(392,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 2)])],
  .comb 2190 [(2087,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub86 = true := by decide +kernel

def _p_Chart1_Step3_sub87 : List BankStep := [
  .comb 2191 [(396,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 1)])],
  .comb 2192 [(998,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2193 [(1000,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2194 [(1001,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub87 = true := by decide +kernel

def _p_Chart1_Step3_sub88 : List BankStep := [
  .comb 2195 [(1289,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 2 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 2 2)])],
  .comb 2196 [(2134,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2197 [(1943,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 2 3 1)])],
  .comb 2198 [(2094,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub88 = true := by decide +kernel

def _p_Chart1_Step3_sub89 : List BankStep := [
  .comb 2199 [(2095,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 2 1 3 1)])],
  .comb 2200 [(1010,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2201 [(1946,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 2 3 2),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 3)])],
  .comb 2202 [(2140,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub89 = true := by decide +kernel

def _p_Chart1_Step3_sub90 : List BankStep := [
  .comb 2203 [(1949,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 2 1 2 3 1),_p_Chart1_Step3_tP 2 (_p_Chart1_Step3_m3 0 1 1 3 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2204 [(852,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0])],
  .comb 2205 [(2099,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 1 1)])],
  .comb 2206 [(1036,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 _p_Chart1_Step3_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub90 = true := by decide +kernel

def _p_Chart1_Step3_sub91 : List BankStep := [
  .comb 2207 [(1429,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 2 3 1)])],
  .comb 2208 [(2102,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 2 1)])],
  .comb 2209 [(865,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 0 2)])],
  .comb 2210 [(1921,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub91 = true := by decide +kernel

def _p_Chart1_Step3_sub92 : List BankStep := [
  .comb 2211 [(1999,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2212 [(1592,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2213 [(1067,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2214 [(908,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub92 = true := by decide +kernel

def _p_Chart1_Step3_sub93 : List BankStep := [
  .comb 2215 [(910,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 1)])],
  .comb 2216 [(1069,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2217 [(917,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2218 [(2112,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub93 = true := by decide +kernel

def _p_Chart1_Step3_sub94 : List BankStep := [
  .comb 2219 [(1723,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 2 2 3 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 2 1 3 2)])],
  .comb 2220 [(1959,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 1 3 2)])],
  .comb 2221 [(2115,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])],
  .comb 2222 [(937,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub94 = true := by decide +kernel

def _p_Chart1_Step3_sub95 : List BankStep := [
  .comb 2223 [(1960,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(684,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 1 2 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2224 [(2118,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 1 1 3 1)])],
  .comb 2225 [(2119,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])],
  .comb 2226 [(954,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub95 = true := by decide +kernel

def _p_Chart1_Step3_sub96 : List BankStep := [
  .comb 2227 [(1736,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 1 1 2 1 3 1)])],
  .comb 2228 [(1680,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 2 1 3 1)])],
  .comb 2229 [(1258,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 3 1)])],
  .comb 2230 [(1744,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub96 = true := by decide +kernel

def _p_Chart1_Step3_sub97 : List BankStep := [
  .comb 2231 [(2123,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 3 1)])],
  .comb 2232 [(1683,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 3 1)])],
  .comb 2233 [(2125,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 3 2)])],
  .comb 2234 [(1275,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub97 = true := by decide +kernel

def _p_Chart1_Step3_sub98 : List BankStep := [
  .comb 2235 [(2090,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m1 2 2)])],
  .comb 2236 [(2191,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m2 0 2 2 1)])],
  .comb 2237 [(999,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 1 2 1)])],
  .comb 2238 [(1285,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 2 1 2 2 1),_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub98 = true := by decide +kernel

def _p_Chart1_Step3_sub99 : List BankStep := [
  .comb 2239 [(2193,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 2 1)])],
  .comb 2240 [(2194,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tP 1 (_p_Chart1_Step3_m2 0 1 1 1)])],
  .comb 2241 [(2133,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 2 2 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 1 1 2 2 3 1)])],
  .comb 2242 [(2196,[_p_Chart1_Step3_tP 1 _p_Chart1_Step3_m0]),(682,[_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 2 1 1 3 1),_p_Chart1_Step3_tN 0 (_p_Chart1_Step3_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step3_sub99 = true := by decide +kernel

def stepChunk3 : List BankStep := _p_Chart1_Step3_sub0 ++ _p_Chart1_Step3_sub1 ++ _p_Chart1_Step3_sub2 ++ _p_Chart1_Step3_sub3 ++ _p_Chart1_Step3_sub4 ++ _p_Chart1_Step3_sub5 ++ _p_Chart1_Step3_sub6 ++ _p_Chart1_Step3_sub7 ++ _p_Chart1_Step3_sub8 ++ _p_Chart1_Step3_sub9 ++ _p_Chart1_Step3_sub10 ++ _p_Chart1_Step3_sub11 ++ _p_Chart1_Step3_sub12 ++ _p_Chart1_Step3_sub13 ++ _p_Chart1_Step3_sub14 ++ _p_Chart1_Step3_sub15 ++ _p_Chart1_Step3_sub16 ++ _p_Chart1_Step3_sub17 ++ _p_Chart1_Step3_sub18 ++ _p_Chart1_Step3_sub19 ++ _p_Chart1_Step3_sub20 ++ _p_Chart1_Step3_sub21 ++ _p_Chart1_Step3_sub22 ++ _p_Chart1_Step3_sub23 ++ _p_Chart1_Step3_sub24 ++ _p_Chart1_Step3_sub25 ++ _p_Chart1_Step3_sub26 ++ _p_Chart1_Step3_sub27 ++ _p_Chart1_Step3_sub28 ++ _p_Chart1_Step3_sub29 ++ _p_Chart1_Step3_sub30 ++ _p_Chart1_Step3_sub31 ++ _p_Chart1_Step3_sub32 ++ _p_Chart1_Step3_sub33 ++ _p_Chart1_Step3_sub34 ++ _p_Chart1_Step3_sub35 ++ _p_Chart1_Step3_sub36 ++ _p_Chart1_Step3_sub37 ++ _p_Chart1_Step3_sub38 ++ _p_Chart1_Step3_sub39 ++ _p_Chart1_Step3_sub40 ++ _p_Chart1_Step3_sub41 ++ _p_Chart1_Step3_sub42 ++ _p_Chart1_Step3_sub43 ++ _p_Chart1_Step3_sub44 ++ _p_Chart1_Step3_sub45 ++ _p_Chart1_Step3_sub46 ++ _p_Chart1_Step3_sub47 ++ _p_Chart1_Step3_sub48 ++ _p_Chart1_Step3_sub49 ++ _p_Chart1_Step3_sub50 ++ _p_Chart1_Step3_sub51 ++ _p_Chart1_Step3_sub52 ++ _p_Chart1_Step3_sub53 ++ _p_Chart1_Step3_sub54 ++ _p_Chart1_Step3_sub55 ++ _p_Chart1_Step3_sub56 ++ _p_Chart1_Step3_sub57 ++ _p_Chart1_Step3_sub58 ++ _p_Chart1_Step3_sub59 ++ _p_Chart1_Step3_sub60 ++ _p_Chart1_Step3_sub61 ++ _p_Chart1_Step3_sub62 ++ _p_Chart1_Step3_sub63 ++ _p_Chart1_Step3_sub64 ++ _p_Chart1_Step3_sub65 ++ _p_Chart1_Step3_sub66 ++ _p_Chart1_Step3_sub67 ++ _p_Chart1_Step3_sub68 ++ _p_Chart1_Step3_sub69 ++ _p_Chart1_Step3_sub70 ++ _p_Chart1_Step3_sub71 ++ _p_Chart1_Step3_sub72 ++ _p_Chart1_Step3_sub73 ++ _p_Chart1_Step3_sub74 ++ _p_Chart1_Step3_sub75 ++ _p_Chart1_Step3_sub76 ++ _p_Chart1_Step3_sub77 ++ _p_Chart1_Step3_sub78 ++ _p_Chart1_Step3_sub79 ++ _p_Chart1_Step3_sub80 ++ _p_Chart1_Step3_sub81 ++ _p_Chart1_Step3_sub82 ++ _p_Chart1_Step3_sub83 ++ _p_Chart1_Step3_sub84 ++ _p_Chart1_Step3_sub85 ++ _p_Chart1_Step3_sub86 ++ _p_Chart1_Step3_sub87 ++ _p_Chart1_Step3_sub88 ++ _p_Chart1_Step3_sub89 ++ _p_Chart1_Step3_sub90 ++ _p_Chart1_Step3_sub91 ++ _p_Chart1_Step3_sub92 ++ _p_Chart1_Step3_sub93 ++ _p_Chart1_Step3_sub94 ++ _p_Chart1_Step3_sub95 ++ _p_Chart1_Step3_sub96 ++ _p_Chart1_Step3_sub97 ++ _p_Chart1_Step3_sub98 ++ _p_Chart1_Step3_sub99

theorem step3_ok : checkStepChunk bank (deg3Guards 1) stepChunk3 = true := by
  unfold stepChunk3 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
