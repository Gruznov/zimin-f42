import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P05H0`: IDs 1280 … 1407

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 5 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P05H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1280, by decide⟩,⟨1281, by decide⟩,⟨1282, by decide⟩,⟨1283, by decide⟩,⟨1284, by decide⟩,⟨1285, by decide⟩,⟨1286, by decide⟩,⟨1287, by decide⟩,⟨1288, by decide⟩,⟨1289, by decide⟩,⟨1290, by decide⟩,⟨1291, by decide⟩,⟨1292, by decide⟩,⟨1293, by decide⟩,⟨1294, by decide⟩,⟨1295, by decide⟩]
def part1 : List (Fin 77381) := [⟨1296, by decide⟩,⟨1297, by decide⟩,⟨1298, by decide⟩,⟨1299, by decide⟩,⟨1300, by decide⟩,⟨1301, by decide⟩,⟨1302, by decide⟩,⟨1303, by decide⟩,⟨1304, by decide⟩,⟨1305, by decide⟩,⟨1306, by decide⟩,⟨1307, by decide⟩,⟨1308, by decide⟩,⟨1309, by decide⟩,⟨1310, by decide⟩,⟨1311, by decide⟩]
def part2 : List (Fin 77381) := [⟨1312, by decide⟩,⟨1313, by decide⟩,⟨1314, by decide⟩,⟨1315, by decide⟩,⟨1316, by decide⟩,⟨1317, by decide⟩,⟨1318, by decide⟩,⟨1319, by decide⟩,⟨1320, by decide⟩,⟨1321, by decide⟩,⟨1322, by decide⟩,⟨1323, by decide⟩,⟨1324, by decide⟩,⟨1325, by decide⟩,⟨1326, by decide⟩,⟨1327, by decide⟩]
def part3 : List (Fin 77381) := [⟨1328, by decide⟩,⟨1329, by decide⟩,⟨1330, by decide⟩,⟨1331, by decide⟩,⟨1332, by decide⟩,⟨1333, by decide⟩,⟨1334, by decide⟩,⟨1335, by decide⟩,⟨1336, by decide⟩,⟨1337, by decide⟩,⟨1338, by decide⟩,⟨1339, by decide⟩,⟨1340, by decide⟩,⟨1341, by decide⟩,⟨1342, by decide⟩,⟨1343, by decide⟩]
def part4 : List (Fin 77381) := [⟨1344, by decide⟩,⟨1345, by decide⟩,⟨1346, by decide⟩,⟨1347, by decide⟩,⟨1348, by decide⟩,⟨1349, by decide⟩,⟨1350, by decide⟩,⟨1351, by decide⟩,⟨1352, by decide⟩,⟨1353, by decide⟩,⟨1354, by decide⟩,⟨1355, by decide⟩,⟨1356, by decide⟩,⟨1357, by decide⟩,⟨1358, by decide⟩,⟨1359, by decide⟩]
def part5 : List (Fin 77381) := [⟨1360, by decide⟩,⟨1361, by decide⟩,⟨1362, by decide⟩,⟨1363, by decide⟩,⟨1364, by decide⟩,⟨1365, by decide⟩,⟨1366, by decide⟩,⟨1367, by decide⟩,⟨1368, by decide⟩,⟨1369, by decide⟩,⟨1370, by decide⟩,⟨1371, by decide⟩,⟨1372, by decide⟩,⟨1373, by decide⟩,⟨1374, by decide⟩,⟨1375, by decide⟩]
def part6 : List (Fin 77381) := [⟨1376, by decide⟩,⟨1377, by decide⟩,⟨1378, by decide⟩,⟨1379, by decide⟩,⟨1380, by decide⟩,⟨1381, by decide⟩,⟨1382, by decide⟩,⟨1383, by decide⟩,⟨1384, by decide⟩,⟨1385, by decide⟩,⟨1386, by decide⟩,⟨1387, by decide⟩,⟨1388, by decide⟩,⟨1389, by decide⟩,⟨1390, by decide⟩,⟨1391, by decide⟩]
def part7 : List (Fin 77381) := [⟨1392, by decide⟩,⟨1393, by decide⟩,⟨1394, by decide⟩,⟨1395, by decide⟩,⟨1396, by decide⟩,⟨1397, by decide⟩,⟨1398, by decide⟩,⟨1399, by decide⟩,⟨1400, by decide⟩,⟨1401, by decide⟩,⟨1402, by decide⟩,⟨1403, by decide⟩,⟨1404, by decide⟩,⟨1405, by decide⟩,⟨1406, by decide⟩,⟨1407, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨5, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨5, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P05H0
