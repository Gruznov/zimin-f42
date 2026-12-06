import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P04H0`: IDs 1024 … 1151

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 4 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P04H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1024, by decide⟩,⟨1025, by decide⟩,⟨1026, by decide⟩,⟨1027, by decide⟩,⟨1028, by decide⟩,⟨1029, by decide⟩,⟨1030, by decide⟩,⟨1031, by decide⟩,⟨1032, by decide⟩,⟨1033, by decide⟩,⟨1034, by decide⟩,⟨1035, by decide⟩,⟨1036, by decide⟩,⟨1037, by decide⟩,⟨1038, by decide⟩,⟨1039, by decide⟩]
def part1 : List (Fin 77381) := [⟨1040, by decide⟩,⟨1041, by decide⟩,⟨1042, by decide⟩,⟨1043, by decide⟩,⟨1044, by decide⟩,⟨1045, by decide⟩,⟨1046, by decide⟩,⟨1047, by decide⟩,⟨1048, by decide⟩,⟨1049, by decide⟩,⟨1050, by decide⟩,⟨1051, by decide⟩,⟨1052, by decide⟩,⟨1053, by decide⟩,⟨1054, by decide⟩,⟨1055, by decide⟩]
def part2 : List (Fin 77381) := [⟨1056, by decide⟩,⟨1057, by decide⟩,⟨1058, by decide⟩,⟨1059, by decide⟩,⟨1060, by decide⟩,⟨1061, by decide⟩,⟨1062, by decide⟩,⟨1063, by decide⟩,⟨1064, by decide⟩,⟨1065, by decide⟩,⟨1066, by decide⟩,⟨1067, by decide⟩,⟨1068, by decide⟩,⟨1069, by decide⟩,⟨1070, by decide⟩,⟨1071, by decide⟩]
def part3 : List (Fin 77381) := [⟨1072, by decide⟩,⟨1073, by decide⟩,⟨1074, by decide⟩,⟨1075, by decide⟩,⟨1076, by decide⟩,⟨1077, by decide⟩,⟨1078, by decide⟩,⟨1079, by decide⟩,⟨1080, by decide⟩,⟨1081, by decide⟩,⟨1082, by decide⟩,⟨1083, by decide⟩,⟨1084, by decide⟩,⟨1085, by decide⟩,⟨1086, by decide⟩,⟨1087, by decide⟩]
def part4 : List (Fin 77381) := [⟨1088, by decide⟩,⟨1089, by decide⟩,⟨1090, by decide⟩,⟨1091, by decide⟩,⟨1092, by decide⟩,⟨1093, by decide⟩,⟨1094, by decide⟩,⟨1095, by decide⟩,⟨1096, by decide⟩,⟨1097, by decide⟩,⟨1098, by decide⟩,⟨1099, by decide⟩,⟨1100, by decide⟩,⟨1101, by decide⟩,⟨1102, by decide⟩,⟨1103, by decide⟩]
def part5 : List (Fin 77381) := [⟨1104, by decide⟩,⟨1105, by decide⟩,⟨1106, by decide⟩,⟨1107, by decide⟩,⟨1108, by decide⟩,⟨1109, by decide⟩,⟨1110, by decide⟩,⟨1111, by decide⟩,⟨1112, by decide⟩,⟨1113, by decide⟩,⟨1114, by decide⟩,⟨1115, by decide⟩,⟨1116, by decide⟩,⟨1117, by decide⟩,⟨1118, by decide⟩,⟨1119, by decide⟩]
def part6 : List (Fin 77381) := [⟨1120, by decide⟩,⟨1121, by decide⟩,⟨1122, by decide⟩,⟨1123, by decide⟩,⟨1124, by decide⟩,⟨1125, by decide⟩,⟨1126, by decide⟩,⟨1127, by decide⟩,⟨1128, by decide⟩,⟨1129, by decide⟩,⟨1130, by decide⟩,⟨1131, by decide⟩,⟨1132, by decide⟩,⟨1133, by decide⟩,⟨1134, by decide⟩,⟨1135, by decide⟩]
def part7 : List (Fin 77381) := [⟨1136, by decide⟩,⟨1137, by decide⟩,⟨1138, by decide⟩,⟨1139, by decide⟩,⟨1140, by decide⟩,⟨1141, by decide⟩,⟨1142, by decide⟩,⟨1143, by decide⟩,⟨1144, by decide⟩,⟨1145, by decide⟩,⟨1146, by decide⟩,⟨1147, by decide⟩,⟨1148, by decide⟩,⟨1149, by decide⟩,⟨1150, by decide⟩,⟨1151, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨4, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨4, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P04H0
