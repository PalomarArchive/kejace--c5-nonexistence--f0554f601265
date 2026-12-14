module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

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

def _p_Chart1_Step1_sub0 : List BankStep := [
  .divGuard 1043 265 1,
  .divGuard 1044 268 0,
  .divGuard 1045 269 0,
  .divGuard 1046 270 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub0 = true := by decide +kernel

def _p_Chart1_Step1_sub1 : List BankStep := [
  .divGuard 1047 271 1,
  .divGuard 1048 272 1,
  .divGuard 1049 1048 2,
  .divGuard 1050 273 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub1 = true := by decide +kernel

def _p_Chart1_Step1_sub2 : List BankStep := [
  .divGuard 1051 1050 1,
  .divGuard 1052 274 1,
  .divGuard 1053 1052 2,
  .divGuard 1054 275 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub2 = true := by decide +kernel

def _p_Chart1_Step1_sub3 : List BankStep := [
  .divGuard 1055 1054 3,
  .divGuard 1056 276 0,
  .divGuard 1057 1056 2,
  .divGuard 1058 277 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub3 = true := by decide +kernel

def _p_Chart1_Step1_sub4 : List BankStep := [
  .divGuard 1059 1058 3,
  .divGuard 1060 278 0,
  .divGuard 1061 1060 3,
  .divGuard 1062 279 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub4 = true := by decide +kernel

def _p_Chart1_Step1_sub5 : List BankStep := [
  .divGuard 1063 1062 1,
  .divGuard 1064 280 0,
  .divGuard 1065 1064 3,
  .divGuard 1066 281 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub5 = true := by decide +kernel

def _p_Chart1_Step1_sub6 : List BankStep := [
  .divGuard 1067 1066 2,
  .divGuard 1068 282 0,
  .divGuard 1069 1068 2,
  .divGuard 1070 283 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub6 = true := by decide +kernel

def _p_Chart1_Step1_sub7 : List BankStep := [
  .divGuard 1071 1070 2,
  .divGuard 1072 1071 3,
  .divGuard 1073 284 0,
  .divGuard 1074 1073 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub7 = true := by decide +kernel

def _p_Chart1_Step1_sub8 : List BankStep := [
  .divGuard 1075 285 1,
  .divGuard 1076 1075 1,
  .divGuard 1077 1076 2,
  .divGuard 1078 1077 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub8 = true := by decide +kernel

def _p_Chart1_Step1_sub9 : List BankStep := [
  .divGuard 1079 286 1,
  .divGuard 1080 1079 2,
  .divGuard 1081 1080 2,
  .divGuard 1082 1081 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub9 = true := by decide +kernel

def _p_Chart1_Step1_sub10 : List BankStep := [
  .divGuard 1083 287 0,
  .divGuard 1084 1083 2,
  .divGuard 1085 1084 2,
  .divGuard 1086 1085 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub10 = true := by decide +kernel

def _p_Chart1_Step1_sub11 : List BankStep := [
  .divGuard 1087 288 1,
  .divGuard 1088 1087 2,
  .divGuard 1089 1088 3,
  .divGuard 1090 1089 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub11 = true := by decide +kernel

def _p_Chart1_Step1_sub12 : List BankStep := [
  .divGuard 1091 289 0,
  .divGuard 1092 1091 2,
  .divGuard 1093 1092 3,
  .divGuard 1094 1093 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub12 = true := by decide +kernel

def _p_Chart1_Step1_sub13 : List BankStep := [
  .divGuard 1095 290 0,
  .divGuard 1096 1095 1,
  .divGuard 1097 1096 2,
  .divGuard 1098 1097 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub13 = true := by decide +kernel

def _p_Chart1_Step1_sub14 : List BankStep := [
  .divGuard 1099 291 1,
  .divGuard 1100 1099 1,
  .divGuard 1101 1100 2,
  .divGuard 1102 1101 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub14 = true := by decide +kernel

def _p_Chart1_Step1_sub15 : List BankStep := [
  .divGuard 1103 292 1,
  .divGuard 1104 1103 1,
  .divGuard 1105 1104 2,
  .divGuard 1106 1105 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub15 = true := by decide +kernel

def _p_Chart1_Step1_sub16 : List BankStep := [
  .divGuard 1107 293 1,
  .divGuard 1108 1107 2,
  .divGuard 1109 1108 3,
  .divGuard 1110 1109 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub16 = true := by decide +kernel

def _p_Chart1_Step1_sub17 : List BankStep := [
  .divGuard 1111 294 0,
  .divGuard 1112 1111 3,
  .divGuard 1113 1112 3,
  .divGuard 1114 295 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub17 = true := by decide +kernel

def _p_Chart1_Step1_sub18 : List BankStep := [
  .divGuard 1115 1114 2,
  .divGuard 1116 1115 3,
  .divGuard 1117 1116 3,
  .divGuard 1118 296 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub18 = true := by decide +kernel

def _p_Chart1_Step1_sub19 : List BankStep := [
  .divGuard 1119 1118 2,
  .divGuard 1120 1119 2,
  .divGuard 1121 1120 3,
  .divGuard 1122 297 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub19 = true := by decide +kernel

def _p_Chart1_Step1_sub20 : List BankStep := [
  .divGuard 1123 1122 1,
  .divGuard 1124 1123 2,
  .divGuard 1125 1124 3,
  .divGuard 1126 298 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub20 = true := by decide +kernel

def _p_Chart1_Step1_sub21 : List BankStep := [
  .divGuard 1127 1126 2,
  .divGuard 1128 1127 2,
  .divGuard 1129 1128 3,
  .divGuard 1130 299 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub21 = true := by decide +kernel

def _p_Chart1_Step1_sub22 : List BankStep := [
  .divGuard 1131 1130 2,
  .divGuard 1132 1131 3,
  .divGuard 1133 1132 3,
  .divGuard 1134 300 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub22 = true := by decide +kernel

def _p_Chart1_Step1_sub23 : List BankStep := [
  .divGuard 1135 1134 0,
  .divGuard 1136 1135 3,
  .divGuard 1137 301 0,
  .divGuard 1138 1137 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub23 = true := by decide +kernel

def _p_Chart1_Step1_sub24 : List BankStep := [
  .divGuard 1139 1138 2,
  .divGuard 1140 1139 3,
  .divGuard 1141 302 0,
  .divGuard 1142 1141 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub24 = true := by decide +kernel

def _p_Chart1_Step1_sub25 : List BankStep := [
  .divGuard 1143 1142 3,
  .divGuard 1144 1143 3,
  .divGuard 1145 303 0,
  .divGuard 1146 1145 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub25 = true := by decide +kernel

def _p_Chart1_Step1_sub26 : List BankStep := [
  .divGuard 1147 1146 1,
  .divGuard 1148 1147 2,
  .divGuard 1149 304 0,
  .divGuard 1150 1149 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub26 = true := by decide +kernel

def _p_Chart1_Step1_sub27 : List BankStep := [
  .divGuard 1151 1150 3,
  .divGuard 1152 305 0,
  .divGuard 1153 1152 2,
  .divGuard 1154 1153 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub27 = true := by decide +kernel

def _p_Chart1_Step1_sub28 : List BankStep := [
  .divGuard 1155 1154 3,
  .divGuard 1156 306 0,
  .divGuard 1157 1156 1,
  .divGuard 1158 1157 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub28 = true := by decide +kernel

def _p_Chart1_Step1_sub29 : List BankStep := [
  .divGuard 1159 1158 2,
  .divGuard 1160 307 0,
  .divGuard 1161 1160 0,
  .divGuard 1162 1161 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub29 = true := by decide +kernel

def _p_Chart1_Step1_sub30 : List BankStep := [
  .divGuard 1163 1162 3,
  .divGuard 1164 308 0,
  .divGuard 1165 1164 1,
  .divGuard 1166 1165 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub30 = true := by decide +kernel

def _p_Chart1_Step1_sub31 : List BankStep := [
  .divGuard 1167 1166 3,
  .divGuard 1168 309 0,
  .divGuard 1169 1168 3,
  .divGuard 1170 1169 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub31 = true := by decide +kernel

def _p_Chart1_Step1_sub32 : List BankStep := [
  .divGuard 1171 310 0,
  .divGuard 1172 1171 0,
  .divGuard 1173 1172 1,
  .divGuard 1174 1173 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub32 = true := by decide +kernel

def _p_Chart1_Step1_sub33 : List BankStep := [
  .divGuard 1175 311 0,
  .divGuard 1176 1175 1,
  .divGuard 1177 1176 1,
  .divGuard 1178 1177 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub33 = true := by decide +kernel

def _p_Chart1_Step1_sub34 : List BankStep := [
  .divGuard 1179 312 0,
  .divGuard 1180 1179 0,
  .divGuard 1181 1180 1,
  .divGuard 1182 1181 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub34 = true := by decide +kernel

def _p_Chart1_Step1_sub35 : List BankStep := [
  .divGuard 1183 313 0,
  .divGuard 1184 1183 1,
  .divGuard 1185 1184 1,
  .divGuard 1186 1185 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub35 = true := by decide +kernel

def _p_Chart1_Step1_sub36 : List BankStep := [
  .divGuard 1187 314 0,
  .divGuard 1188 1187 1,
  .divGuard 1189 1188 1,
  .divGuard 1190 1189 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub36 = true := by decide +kernel

def _p_Chart1_Step1_sub37 : List BankStep := [
  .divGuard 1191 315 0,
  .divGuard 1192 1191 0,
  .divGuard 1193 1192 1,
  .divGuard 1194 1193 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub37 = true := by decide +kernel

def _p_Chart1_Step1_sub38 : List BankStep := [
  .divGuard 1195 316 0,
  .divGuard 1196 1195 1,
  .divGuard 1197 1196 1,
  .divGuard 1198 1197 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub38 = true := by decide +kernel

def _p_Chart1_Step1_sub39 : List BankStep := [
  .divGuard 1199 317 0,
  .divGuard 1200 1199 3,
  .divGuard 1201 1200 3,
  .divGuard 1202 318 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub39 = true := by decide +kernel

def _p_Chart1_Step1_sub40 : List BankStep := [
  .divGuard 1203 1202 1,
  .divGuard 1204 1203 1,
  .divGuard 1205 1204 2,
  .divGuard 1206 319 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub40 = true := by decide +kernel

def _p_Chart1_Step1_sub41 : List BankStep := [
  .divGuard 1207 1206 0,
  .divGuard 1208 1207 1,
  .divGuard 1209 1208 2,
  .divGuard 1210 320 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub41 = true := by decide +kernel

def _p_Chart1_Step1_sub42 : List BankStep := [
  .divGuard 1211 1210 1,
  .divGuard 1212 1211 1,
  .divGuard 1213 1212 2,
  .divGuard 1214 321 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub42 = true := by decide +kernel

def _p_Chart1_Step1_sub43 : List BankStep := [
  .divGuard 1215 1214 1,
  .divGuard 1216 1215 2,
  .divGuard 1217 322 0,
  .divGuard 1218 1217 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub43 = true := by decide +kernel

def _p_Chart1_Step1_sub44 : List BankStep := [
  .divGuard 1219 1218 2,
  .divGuard 1220 324 1,
  .divGuard 1221 1220 2,
  .divGuard 1222 1221 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub44 = true := by decide +kernel

def _p_Chart1_Step1_sub45 : List BankStep := [
  .divGuard 1223 325 3,
  .divGuard 1224 326 2,
  .divGuard 1225 327 1,
  .divGuard 1226 1225 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub45 = true := by decide +kernel

def _p_Chart1_Step1_sub46 : List BankStep := [
  .divGuard 1227 328 3,
  .divGuard 1228 329 2,
  .divGuard 1229 330 0,
  .divGuard 1230 331 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub46 = true := by decide +kernel

def _p_Chart1_Step1_sub47 : List BankStep := [
  .divGuard 1231 332 2,
  .divGuard 1232 1231 2,
  .divGuard 1233 333 1,
  .divGuard 1234 334 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub47 = true := by decide +kernel

def _p_Chart1_Step1_sub48 : List BankStep := [
  .divGuard 1235 335 1,
  .divGuard 1236 336 1,
  .divGuard 1237 337 0,
  .divGuard 1238 338 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub48 = true := by decide +kernel

def _p_Chart1_Step1_sub49 : List BankStep := [
  .divGuard 1239 339 2,
  .divGuard 1240 340 3,
  .divGuard 1241 341 3,
  .divGuard 1242 342 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub49 = true := by decide +kernel

def _p_Chart1_Step1_sub50 : List BankStep := [
  .divGuard 1243 1242 1,
  .divGuard 1244 1243 3,
  .divGuard 1245 343 1,
  .divGuard 1246 344 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub50 = true := by decide +kernel

def _p_Chart1_Step1_sub51 : List BankStep := [
  .divGuard 1247 345 3,
  .divGuard 1248 346 0,
  .divGuard 1249 1248 2,
  .divGuard 1250 1249 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub51 = true := by decide +kernel

def _p_Chart1_Step1_sub52 : List BankStep := [
  .divGuard 1251 347 0,
  .divGuard 1252 348 0,
  .divGuard 1253 349 1,
  .divGuard 1254 350 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub52 = true := by decide +kernel

def _p_Chart1_Step1_sub53 : List BankStep := [
  .divGuard 1255 351 0,
  .divGuard 1256 352 3,
  .divGuard 1257 356 2,
  .divGuard 1258 359 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub53 = true := by decide +kernel

def _p_Chart1_Step1_sub54 : List BankStep := [
  .divGuard 1259 360 3,
  .divGuard 1260 363 1,
  .divGuard 1261 365 0,
  .divGuard 1262 366 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub54 = true := by decide +kernel

def _p_Chart1_Step1_sub55 : List BankStep := [
  .divGuard 1263 369 2,
  .divGuard 1264 371 0,
  .divGuard 1265 372 3,
  .divGuard 1266 373 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub55 = true := by decide +kernel

def _p_Chart1_Step1_sub56 : List BankStep := [
  .divGuard 1267 374 3,
  .divGuard 1268 375 3,
  .divGuard 1269 376 3,
  .divGuard 1270 377 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub56 = true := by decide +kernel

def _p_Chart1_Step1_sub57 : List BankStep := [
  .divGuard 1271 378 3,
  .divGuard 1272 381 2,
  .divGuard 1273 383 0,
  .divGuard 1274 391 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub57 = true := by decide +kernel

def _p_Chart1_Step1_sub58 : List BankStep := [
  .divGuard 1275 393 0,
  .divGuard 1276 394 2,
  .divGuard 1277 395 2,
  .divGuard 1278 397 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub58 = true := by decide +kernel

def _p_Chart1_Step1_sub59 : List BankStep := [
  .divGuard 1279 398 1,
  .divGuard 1280 399 2,
  .divGuard 1281 400 0,
  .divGuard 1282 401 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub59 = true := by decide +kernel

def _p_Chart1_Step1_sub60 : List BankStep := [
  .divGuard 1283 402 0,
  .divGuard 1284 403 1,
  .divGuard 1285 404 0,
  .divGuard 1286 405 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub60 = true := by decide +kernel

def _p_Chart1_Step1_sub61 : List BankStep := [
  .divGuard 1287 406 0,
  .divGuard 1288 407 0,
  .divGuard 1289 408 0,
  .divGuard 1290 409 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub61 = true := by decide +kernel

def _p_Chart1_Step1_sub62 : List BankStep := [
  .divGuard 1291 410 1,
  .divGuard 1292 411 2,
  .divGuard 1293 412 3,
  .divGuard 1294 413 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub62 = true := by decide +kernel

def _p_Chart1_Step1_sub63 : List BankStep := [
  .divGuard 1295 414 1,
  .divGuard 1296 415 3,
  .divGuard 1297 416 3,
  .divGuard 1298 417 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub63 = true := by decide +kernel

def _p_Chart1_Step1_sub64 : List BankStep := [
  .divGuard 1299 418 3,
  .divGuard 1300 419 0,
  .divGuard 1301 420 2,
  .divGuard 1302 421 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub64 = true := by decide +kernel

def _p_Chart1_Step1_sub65 : List BankStep := [
  .divGuard 1303 422 3,
  .divGuard 1304 423 3,
  .divGuard 1305 424 2,
  .divGuard 1306 425 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub65 = true := by decide +kernel

def _p_Chart1_Step1_sub66 : List BankStep := [
  .divGuard 1307 426 3,
  .divGuard 1308 427 0,
  .divGuard 1309 428 3,
  .divGuard 1310 429 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub66 = true := by decide +kernel

def _p_Chart1_Step1_sub67 : List BankStep := [
  .divGuard 1311 430 2,
  .divGuard 1312 431 3,
  .divGuard 1313 432 3,
  .divGuard 1314 433 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub67 = true := by decide +kernel

def _p_Chart1_Step1_sub68 : List BankStep := [
  .divGuard 1315 434 3,
  .divGuard 1316 435 2,
  .divGuard 1317 436 0,
  .divGuard 1318 437 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub68 = true := by decide +kernel

def _p_Chart1_Step1_sub69 : List BankStep := [
  .divGuard 1319 438 1,
  .divGuard 1320 439 0,
  .divGuard 1321 440 0,
  .divGuard 1322 441 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub69 = true := by decide +kernel

def _p_Chart1_Step1_sub70 : List BankStep := [
  .divGuard 1323 442 0,
  .divGuard 1324 443 0,
  .divGuard 1325 444 2,
  .divGuard 1326 445 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub70 = true := by decide +kernel

def _p_Chart1_Step1_sub71 : List BankStep := [
  .divGuard 1327 446 1,
  .divGuard 1328 447 1,
  .divGuard 1329 448 1,
  .divGuard 1330 449 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub71 = true := by decide +kernel

def _p_Chart1_Step1_sub72 : List BankStep := [
  .divGuard 1331 450 2,
  .divGuard 1332 451 1,
  .divGuard 1333 452 1,
  .divGuard 1334 453 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub72 = true := by decide +kernel

def _p_Chart1_Step1_sub73 : List BankStep := [
  .divGuard 1335 454 1,
  .divGuard 1336 455 2,
  .divGuard 1337 456 2,
  .divGuard 1338 457 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub73 = true := by decide +kernel

def _p_Chart1_Step1_sub74 : List BankStep := [
  .divGuard 1339 458 2,
  .divGuard 1340 459 3,
  .divGuard 1341 460 3,
  .divGuard 1342 461 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub74 = true := by decide +kernel

def _p_Chart1_Step1_sub75 : List BankStep := [
  .divGuard 1343 462 1,
  .divGuard 1344 463 1,
  .divGuard 1345 464 3,
  .divGuard 1346 465 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub75 = true := by decide +kernel

def _p_Chart1_Step1_sub76 : List BankStep := [
  .divGuard 1347 466 1,
  .divGuard 1348 467 1,
  .divGuard 1349 468 2,
  .divGuard 1350 469 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub76 = true := by decide +kernel

def _p_Chart1_Step1_sub77 : List BankStep := [
  .divGuard 1351 470 2,
  .divGuard 1352 471 1,
  .divGuard 1353 472 3,
  .divGuard 1354 473 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub77 = true := by decide +kernel

def _p_Chart1_Step1_sub78 : List BankStep := [
  .divGuard 1355 474 2,
  .divGuard 1356 475 2,
  .divGuard 1357 476 1,
  .divGuard 1358 477 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub78 = true := by decide +kernel

def _p_Chart1_Step1_sub79 : List BankStep := [
  .divGuard 1359 478 2,
  .divGuard 1360 479 3,
  .divGuard 1361 480 1,
  .divGuard 1362 481 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub79 = true := by decide +kernel

def _p_Chart1_Step1_sub80 : List BankStep := [
  .divGuard 1363 482 3,
  .divGuard 1364 483 1,
  .divGuard 1365 484 2,
  .divGuard 1366 485 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub80 = true := by decide +kernel

def _p_Chart1_Step1_sub81 : List BankStep := [
  .divGuard 1367 486 1,
  .divGuard 1368 487 1,
  .divGuard 1369 488 2,
  .divGuard 1370 489 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub81 = true := by decide +kernel

def _p_Chart1_Step1_sub82 : List BankStep := [
  .divGuard 1371 490 0,
  .divGuard 1372 491 2,
  .divGuard 1373 492 2,
  .divGuard 1374 493 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub82 = true := by decide +kernel

def _p_Chart1_Step1_sub83 : List BankStep := [
  .divGuard 1375 494 3,
  .divGuard 1376 495 0,
  .divGuard 1377 496 2,
  .divGuard 1378 497 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub83 = true := by decide +kernel

def _p_Chart1_Step1_sub84 : List BankStep := [
  .divGuard 1379 498 2,
  .divGuard 1380 499 3,
  .divGuard 1381 500 2,
  .divGuard 1382 501 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub84 = true := by decide +kernel

def _p_Chart1_Step1_sub85 : List BankStep := [
  .divGuard 1383 502 0,
  .divGuard 1384 503 1,
  .divGuard 1385 504 0,
  .divGuard 1386 505 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub85 = true := by decide +kernel

def _p_Chart1_Step1_sub86 : List BankStep := [
  .divGuard 1387 506 0,
  .divGuard 1388 507 0,
  .divGuard 1389 508 1,
  .divGuard 1390 509 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub86 = true := by decide +kernel

def _p_Chart1_Step1_sub87 : List BankStep := [
  .divGuard 1391 510 1,
  .divGuard 1392 511 0,
  .divGuard 1393 512 1,
  .divGuard 1394 513 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub87 = true := by decide +kernel

def _p_Chart1_Step1_sub88 : List BankStep := [
  .divGuard 1395 514 1,
  .divGuard 1396 515 3,
  .divGuard 1397 516 3,
  .divGuard 1398 517 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub88 = true := by decide +kernel

def _p_Chart1_Step1_sub89 : List BankStep := [
  .divGuard 1399 518 3,
  .divGuard 1400 519 0,
  .divGuard 1401 520 2,
  .divGuard 1402 521 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub89 = true := by decide +kernel

def _p_Chart1_Step1_sub90 : List BankStep := [
  .divGuard 1403 522 1,
  .divGuard 1404 523 3,
  .divGuard 1405 524 1,
  .divGuard 1406 525 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub90 = true := by decide +kernel

def _p_Chart1_Step1_sub91 : List BankStep := [
  .divGuard 1407 526 3,
  .divGuard 1408 527 2,
  .divGuard 1409 528 0,
  .divGuard 1410 529 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub91 = true := by decide +kernel

def _p_Chart1_Step1_sub92 : List BankStep := [
  .divGuard 1411 530 0,
  .divGuard 1412 531 0,
  .divGuard 1413 532 3,
  .divGuard 1414 533 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub92 = true := by decide +kernel

def _p_Chart1_Step1_sub93 : List BankStep := [
  .divGuard 1415 534 2,
  .divGuard 1416 535 3,
  .divGuard 1417 536 2,
  .divGuard 1418 537 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub93 = true := by decide +kernel

def _p_Chart1_Step1_sub94 : List BankStep := [
  .divGuard 1419 538 0,
  .divGuard 1420 539 1,
  .divGuard 1421 1420 2,
  .divGuard 1422 540 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub94 = true := by decide +kernel

def _p_Chart1_Step1_sub95 : List BankStep := [
  .divGuard 1423 541 2,
  .divGuard 1424 542 3,
  .divGuard 1425 543 3,
  .divGuard 1426 544 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub95 = true := by decide +kernel

def _p_Chart1_Step1_sub96 : List BankStep := [
  .divGuard 1427 545 0,
  .divGuard 1428 546 1,
  .divGuard 1429 1428 2,
  .divGuard 1430 547 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub96 = true := by decide +kernel

def _p_Chart1_Step1_sub97 : List BankStep := [
  .divGuard 1431 548 3,
  .divGuard 1432 549 0,
  .divGuard 1433 1432 0,
  .divGuard 1434 1433 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub97 = true := by decide +kernel

def _p_Chart1_Step1_sub98 : List BankStep := [
  .divGuard 1435 1434 2,
  .divGuard 1436 1435 3,
  .divGuard 1437 550 0,
  .divGuard 1438 1437 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub98 = true := by decide +kernel

def _p_Chart1_Step1_sub99 : List BankStep := [
  .divGuard 1439 1438 1,
  .divGuard 1440 1439 2,
  .divGuard 1441 1440 3,
  .divGuard 1442 551 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step1_sub99 = true := by decide +kernel

def stepChunk1 : List BankStep := _p_Chart1_Step1_sub0 ++ _p_Chart1_Step1_sub1 ++ _p_Chart1_Step1_sub2 ++ _p_Chart1_Step1_sub3 ++ _p_Chart1_Step1_sub4 ++ _p_Chart1_Step1_sub5 ++ _p_Chart1_Step1_sub6 ++ _p_Chart1_Step1_sub7 ++ _p_Chart1_Step1_sub8 ++ _p_Chart1_Step1_sub9 ++ _p_Chart1_Step1_sub10 ++ _p_Chart1_Step1_sub11 ++ _p_Chart1_Step1_sub12 ++ _p_Chart1_Step1_sub13 ++ _p_Chart1_Step1_sub14 ++ _p_Chart1_Step1_sub15 ++ _p_Chart1_Step1_sub16 ++ _p_Chart1_Step1_sub17 ++ _p_Chart1_Step1_sub18 ++ _p_Chart1_Step1_sub19 ++ _p_Chart1_Step1_sub20 ++ _p_Chart1_Step1_sub21 ++ _p_Chart1_Step1_sub22 ++ _p_Chart1_Step1_sub23 ++ _p_Chart1_Step1_sub24 ++ _p_Chart1_Step1_sub25 ++ _p_Chart1_Step1_sub26 ++ _p_Chart1_Step1_sub27 ++ _p_Chart1_Step1_sub28 ++ _p_Chart1_Step1_sub29 ++ _p_Chart1_Step1_sub30 ++ _p_Chart1_Step1_sub31 ++ _p_Chart1_Step1_sub32 ++ _p_Chart1_Step1_sub33 ++ _p_Chart1_Step1_sub34 ++ _p_Chart1_Step1_sub35 ++ _p_Chart1_Step1_sub36 ++ _p_Chart1_Step1_sub37 ++ _p_Chart1_Step1_sub38 ++ _p_Chart1_Step1_sub39 ++ _p_Chart1_Step1_sub40 ++ _p_Chart1_Step1_sub41 ++ _p_Chart1_Step1_sub42 ++ _p_Chart1_Step1_sub43 ++ _p_Chart1_Step1_sub44 ++ _p_Chart1_Step1_sub45 ++ _p_Chart1_Step1_sub46 ++ _p_Chart1_Step1_sub47 ++ _p_Chart1_Step1_sub48 ++ _p_Chart1_Step1_sub49 ++ _p_Chart1_Step1_sub50 ++ _p_Chart1_Step1_sub51 ++ _p_Chart1_Step1_sub52 ++ _p_Chart1_Step1_sub53 ++ _p_Chart1_Step1_sub54 ++ _p_Chart1_Step1_sub55 ++ _p_Chart1_Step1_sub56 ++ _p_Chart1_Step1_sub57 ++ _p_Chart1_Step1_sub58 ++ _p_Chart1_Step1_sub59 ++ _p_Chart1_Step1_sub60 ++ _p_Chart1_Step1_sub61 ++ _p_Chart1_Step1_sub62 ++ _p_Chart1_Step1_sub63 ++ _p_Chart1_Step1_sub64 ++ _p_Chart1_Step1_sub65 ++ _p_Chart1_Step1_sub66 ++ _p_Chart1_Step1_sub67 ++ _p_Chart1_Step1_sub68 ++ _p_Chart1_Step1_sub69 ++ _p_Chart1_Step1_sub70 ++ _p_Chart1_Step1_sub71 ++ _p_Chart1_Step1_sub72 ++ _p_Chart1_Step1_sub73 ++ _p_Chart1_Step1_sub74 ++ _p_Chart1_Step1_sub75 ++ _p_Chart1_Step1_sub76 ++ _p_Chart1_Step1_sub77 ++ _p_Chart1_Step1_sub78 ++ _p_Chart1_Step1_sub79 ++ _p_Chart1_Step1_sub80 ++ _p_Chart1_Step1_sub81 ++ _p_Chart1_Step1_sub82 ++ _p_Chart1_Step1_sub83 ++ _p_Chart1_Step1_sub84 ++ _p_Chart1_Step1_sub85 ++ _p_Chart1_Step1_sub86 ++ _p_Chart1_Step1_sub87 ++ _p_Chart1_Step1_sub88 ++ _p_Chart1_Step1_sub89 ++ _p_Chart1_Step1_sub90 ++ _p_Chart1_Step1_sub91 ++ _p_Chart1_Step1_sub92 ++ _p_Chart1_Step1_sub93 ++ _p_Chart1_Step1_sub94 ++ _p_Chart1_Step1_sub95 ++ _p_Chart1_Step1_sub96 ++ _p_Chart1_Step1_sub97 ++ _p_Chart1_Step1_sub98 ++ _p_Chart1_Step1_sub99

theorem step1_ok : checkStepChunk bank (deg3Guards 1) stepChunk1 = true := by
  unfold stepChunk1 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
