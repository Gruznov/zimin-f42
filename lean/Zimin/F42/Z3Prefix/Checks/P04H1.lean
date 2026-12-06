import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P04H1`: IDs 1152 … 1279

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 4 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P04H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1152, by decide⟩,⟨1153, by decide⟩,⟨1154, by decide⟩,⟨1155, by decide⟩,⟨1156, by decide⟩,⟨1157, by decide⟩,⟨1158, by decide⟩,⟨1159, by decide⟩,⟨1160, by decide⟩,⟨1161, by decide⟩,⟨1162, by decide⟩,⟨1163, by decide⟩,⟨1164, by decide⟩,⟨1165, by decide⟩,⟨1166, by decide⟩,⟨1167, by decide⟩]
def part1 : List (Fin 77381) := [⟨1168, by decide⟩,⟨1169, by decide⟩,⟨1170, by decide⟩,⟨1171, by decide⟩,⟨1172, by decide⟩,⟨1173, by decide⟩,⟨1174, by decide⟩,⟨1175, by decide⟩,⟨1176, by decide⟩,⟨1177, by decide⟩,⟨1178, by decide⟩,⟨1179, by decide⟩,⟨1180, by decide⟩,⟨1181, by decide⟩,⟨1182, by decide⟩,⟨1183, by decide⟩]
def part2 : List (Fin 77381) := [⟨1184, by decide⟩,⟨1185, by decide⟩,⟨1186, by decide⟩,⟨1187, by decide⟩,⟨1188, by decide⟩,⟨1189, by decide⟩,⟨1190, by decide⟩,⟨1191, by decide⟩,⟨1192, by decide⟩,⟨1193, by decide⟩,⟨1194, by decide⟩,⟨1195, by decide⟩,⟨1196, by decide⟩,⟨1197, by decide⟩,⟨1198, by decide⟩,⟨1199, by decide⟩]
def part3 : List (Fin 77381) := [⟨1200, by decide⟩,⟨1201, by decide⟩,⟨1202, by decide⟩,⟨1203, by decide⟩,⟨1204, by decide⟩,⟨1205, by decide⟩,⟨1206, by decide⟩,⟨1207, by decide⟩,⟨1208, by decide⟩,⟨1209, by decide⟩,⟨1210, by decide⟩,⟨1211, by decide⟩,⟨1212, by decide⟩,⟨1213, by decide⟩,⟨1214, by decide⟩,⟨1215, by decide⟩]
def part4 : List (Fin 77381) := [⟨1216, by decide⟩,⟨1217, by decide⟩,⟨1218, by decide⟩,⟨1219, by decide⟩,⟨1220, by decide⟩,⟨1221, by decide⟩,⟨1222, by decide⟩,⟨1223, by decide⟩,⟨1224, by decide⟩,⟨1225, by decide⟩,⟨1226, by decide⟩,⟨1227, by decide⟩,⟨1228, by decide⟩,⟨1229, by decide⟩,⟨1230, by decide⟩,⟨1231, by decide⟩]
def part5 : List (Fin 77381) := [⟨1232, by decide⟩,⟨1233, by decide⟩,⟨1234, by decide⟩,⟨1235, by decide⟩,⟨1236, by decide⟩,⟨1237, by decide⟩,⟨1238, by decide⟩,⟨1239, by decide⟩,⟨1240, by decide⟩,⟨1241, by decide⟩,⟨1242, by decide⟩,⟨1243, by decide⟩,⟨1244, by decide⟩,⟨1245, by decide⟩,⟨1246, by decide⟩,⟨1247, by decide⟩]
def part6 : List (Fin 77381) := [⟨1248, by decide⟩,⟨1249, by decide⟩,⟨1250, by decide⟩,⟨1251, by decide⟩,⟨1252, by decide⟩,⟨1253, by decide⟩,⟨1254, by decide⟩,⟨1255, by decide⟩,⟨1256, by decide⟩,⟨1257, by decide⟩,⟨1258, by decide⟩,⟨1259, by decide⟩,⟨1260, by decide⟩,⟨1261, by decide⟩,⟨1262, by decide⟩,⟨1263, by decide⟩]
def part7 : List (Fin 77381) := [⟨1264, by decide⟩,⟨1265, by decide⟩,⟨1266, by decide⟩,⟨1267, by decide⟩,⟨1268, by decide⟩,⟨1269, by decide⟩,⟨1270, by decide⟩,⟨1271, by decide⟩,⟨1272, by decide⟩,⟨1273, by decide⟩,⟨1274, by decide⟩,⟨1275, by decide⟩,⟨1276, by decide⟩,⟨1277, by decide⟩,⟨1278, by decide⟩,⟨1279, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨4, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨4, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P04H1
