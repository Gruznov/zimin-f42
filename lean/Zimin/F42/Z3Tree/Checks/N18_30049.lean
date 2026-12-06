import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30049`: IDs 30049 … 30176

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30049 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30049
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30049, by decide⟩,⟨30050, by decide⟩,⟨30051, by decide⟩,⟨30052, by decide⟩,⟨30053, by decide⟩,⟨30054, by decide⟩,⟨30055, by decide⟩,⟨30056, by decide⟩,⟨30057, by decide⟩,⟨30058, by decide⟩,⟨30059, by decide⟩,⟨30060, by decide⟩,⟨30061, by decide⟩,⟨30062, by decide⟩,⟨30063, by decide⟩,⟨30064, by decide⟩]
def part1 : List (Fin 77381) := [⟨30065, by decide⟩,⟨30066, by decide⟩,⟨30067, by decide⟩,⟨30068, by decide⟩,⟨30069, by decide⟩,⟨30070, by decide⟩,⟨30071, by decide⟩,⟨30072, by decide⟩,⟨30073, by decide⟩,⟨30074, by decide⟩,⟨30075, by decide⟩,⟨30076, by decide⟩,⟨30077, by decide⟩,⟨30078, by decide⟩,⟨30079, by decide⟩,⟨30080, by decide⟩]
def part2 : List (Fin 77381) := [⟨30081, by decide⟩,⟨30082, by decide⟩,⟨30083, by decide⟩,⟨30084, by decide⟩,⟨30085, by decide⟩,⟨30086, by decide⟩,⟨30087, by decide⟩,⟨30088, by decide⟩,⟨30089, by decide⟩,⟨30090, by decide⟩,⟨30091, by decide⟩,⟨30092, by decide⟩,⟨30093, by decide⟩,⟨30094, by decide⟩,⟨30095, by decide⟩,⟨30096, by decide⟩]
def part3 : List (Fin 77381) := [⟨30097, by decide⟩,⟨30098, by decide⟩,⟨30099, by decide⟩,⟨30100, by decide⟩,⟨30101, by decide⟩,⟨30102, by decide⟩,⟨30103, by decide⟩,⟨30104, by decide⟩,⟨30105, by decide⟩,⟨30106, by decide⟩,⟨30107, by decide⟩,⟨30108, by decide⟩,⟨30109, by decide⟩,⟨30110, by decide⟩,⟨30111, by decide⟩,⟨30112, by decide⟩]
def part4 : List (Fin 77381) := [⟨30113, by decide⟩,⟨30114, by decide⟩,⟨30115, by decide⟩,⟨30116, by decide⟩,⟨30117, by decide⟩,⟨30118, by decide⟩,⟨30119, by decide⟩,⟨30120, by decide⟩,⟨30121, by decide⟩,⟨30122, by decide⟩,⟨30123, by decide⟩,⟨30124, by decide⟩,⟨30125, by decide⟩,⟨30126, by decide⟩,⟨30127, by decide⟩,⟨30128, by decide⟩]
def part5 : List (Fin 77381) := [⟨30129, by decide⟩,⟨30130, by decide⟩,⟨30131, by decide⟩,⟨30132, by decide⟩,⟨30133, by decide⟩,⟨30134, by decide⟩,⟨30135, by decide⟩,⟨30136, by decide⟩,⟨30137, by decide⟩,⟨30138, by decide⟩,⟨30139, by decide⟩,⟨30140, by decide⟩,⟨30141, by decide⟩,⟨30142, by decide⟩,⟨30143, by decide⟩,⟨30144, by decide⟩]
def part6 : List (Fin 77381) := [⟨30145, by decide⟩,⟨30146, by decide⟩,⟨30147, by decide⟩,⟨30148, by decide⟩,⟨30149, by decide⟩,⟨30150, by decide⟩,⟨30151, by decide⟩,⟨30152, by decide⟩,⟨30153, by decide⟩,⟨30154, by decide⟩,⟨30155, by decide⟩,⟨30156, by decide⟩,⟨30157, by decide⟩,⟨30158, by decide⟩,⟨30159, by decide⟩,⟨30160, by decide⟩]
def part7 : List (Fin 77381) := [⟨30161, by decide⟩,⟨30162, by decide⟩,⟨30163, by decide⟩,⟨30164, by decide⟩,⟨30165, by decide⟩,⟨30166, by decide⟩,⟨30167, by decide⟩,⟨30168, by decide⟩,⟨30169, by decide⟩,⟨30170, by decide⟩,⟨30171, by decide⟩,⟨30172, by decide⟩,⟨30173, by decide⟩,⟨30174, by decide⟩,⟨30175, by decide⟩,⟨30176, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30049 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30049 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30049
