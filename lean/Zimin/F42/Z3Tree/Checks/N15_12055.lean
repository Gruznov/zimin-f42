import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12055`: IDs 12055 … 12182

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12055 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12055
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12055, by decide⟩,⟨12056, by decide⟩,⟨12057, by decide⟩,⟨12058, by decide⟩,⟨12059, by decide⟩,⟨12060, by decide⟩,⟨12061, by decide⟩,⟨12062, by decide⟩,⟨12063, by decide⟩,⟨12064, by decide⟩,⟨12065, by decide⟩,⟨12066, by decide⟩,⟨12067, by decide⟩,⟨12068, by decide⟩,⟨12069, by decide⟩,⟨12070, by decide⟩]
def part1 : List (Fin 77381) := [⟨12071, by decide⟩,⟨12072, by decide⟩,⟨12073, by decide⟩,⟨12074, by decide⟩,⟨12075, by decide⟩,⟨12076, by decide⟩,⟨12077, by decide⟩,⟨12078, by decide⟩,⟨12079, by decide⟩,⟨12080, by decide⟩,⟨12081, by decide⟩,⟨12082, by decide⟩,⟨12083, by decide⟩,⟨12084, by decide⟩,⟨12085, by decide⟩,⟨12086, by decide⟩]
def part2 : List (Fin 77381) := [⟨12087, by decide⟩,⟨12088, by decide⟩,⟨12089, by decide⟩,⟨12090, by decide⟩,⟨12091, by decide⟩,⟨12092, by decide⟩,⟨12093, by decide⟩,⟨12094, by decide⟩,⟨12095, by decide⟩,⟨12096, by decide⟩,⟨12097, by decide⟩,⟨12098, by decide⟩,⟨12099, by decide⟩,⟨12100, by decide⟩,⟨12101, by decide⟩,⟨12102, by decide⟩]
def part3 : List (Fin 77381) := [⟨12103, by decide⟩,⟨12104, by decide⟩,⟨12105, by decide⟩,⟨12106, by decide⟩,⟨12107, by decide⟩,⟨12108, by decide⟩,⟨12109, by decide⟩,⟨12110, by decide⟩,⟨12111, by decide⟩,⟨12112, by decide⟩,⟨12113, by decide⟩,⟨12114, by decide⟩,⟨12115, by decide⟩,⟨12116, by decide⟩,⟨12117, by decide⟩,⟨12118, by decide⟩]
def part4 : List (Fin 77381) := [⟨12119, by decide⟩,⟨12120, by decide⟩,⟨12121, by decide⟩,⟨12122, by decide⟩,⟨12123, by decide⟩,⟨12124, by decide⟩,⟨12125, by decide⟩,⟨12126, by decide⟩,⟨12127, by decide⟩,⟨12128, by decide⟩,⟨12129, by decide⟩,⟨12130, by decide⟩,⟨12131, by decide⟩,⟨12132, by decide⟩,⟨12133, by decide⟩,⟨12134, by decide⟩]
def part5 : List (Fin 77381) := [⟨12135, by decide⟩,⟨12136, by decide⟩,⟨12137, by decide⟩,⟨12138, by decide⟩,⟨12139, by decide⟩,⟨12140, by decide⟩,⟨12141, by decide⟩,⟨12142, by decide⟩,⟨12143, by decide⟩,⟨12144, by decide⟩,⟨12145, by decide⟩,⟨12146, by decide⟩,⟨12147, by decide⟩,⟨12148, by decide⟩,⟨12149, by decide⟩,⟨12150, by decide⟩]
def part6 : List (Fin 77381) := [⟨12151, by decide⟩,⟨12152, by decide⟩,⟨12153, by decide⟩,⟨12154, by decide⟩,⟨12155, by decide⟩,⟨12156, by decide⟩,⟨12157, by decide⟩,⟨12158, by decide⟩,⟨12159, by decide⟩,⟨12160, by decide⟩,⟨12161, by decide⟩,⟨12162, by decide⟩,⟨12163, by decide⟩,⟨12164, by decide⟩,⟨12165, by decide⟩,⟨12166, by decide⟩]
def part7 : List (Fin 77381) := [⟨12167, by decide⟩,⟨12168, by decide⟩,⟨12169, by decide⟩,⟨12170, by decide⟩,⟨12171, by decide⟩,⟨12172, by decide⟩,⟨12173, by decide⟩,⟨12174, by decide⟩,⟨12175, by decide⟩,⟨12176, by decide⟩,⟨12177, by decide⟩,⟨12178, by decide⟩,⟨12179, by decide⟩,⟨12180, by decide⟩,⟨12181, by decide⟩,⟨12182, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12055 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12055 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12055
