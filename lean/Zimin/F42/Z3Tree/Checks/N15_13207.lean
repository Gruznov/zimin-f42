import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13207`: IDs 13207 … 13334

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13207 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13207
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13207, by decide⟩,⟨13208, by decide⟩,⟨13209, by decide⟩,⟨13210, by decide⟩,⟨13211, by decide⟩,⟨13212, by decide⟩,⟨13213, by decide⟩,⟨13214, by decide⟩,⟨13215, by decide⟩,⟨13216, by decide⟩,⟨13217, by decide⟩,⟨13218, by decide⟩,⟨13219, by decide⟩,⟨13220, by decide⟩,⟨13221, by decide⟩,⟨13222, by decide⟩]
def part1 : List (Fin 77381) := [⟨13223, by decide⟩,⟨13224, by decide⟩,⟨13225, by decide⟩,⟨13226, by decide⟩,⟨13227, by decide⟩,⟨13228, by decide⟩,⟨13229, by decide⟩,⟨13230, by decide⟩,⟨13231, by decide⟩,⟨13232, by decide⟩,⟨13233, by decide⟩,⟨13234, by decide⟩,⟨13235, by decide⟩,⟨13236, by decide⟩,⟨13237, by decide⟩,⟨13238, by decide⟩]
def part2 : List (Fin 77381) := [⟨13239, by decide⟩,⟨13240, by decide⟩,⟨13241, by decide⟩,⟨13242, by decide⟩,⟨13243, by decide⟩,⟨13244, by decide⟩,⟨13245, by decide⟩,⟨13246, by decide⟩,⟨13247, by decide⟩,⟨13248, by decide⟩,⟨13249, by decide⟩,⟨13250, by decide⟩,⟨13251, by decide⟩,⟨13252, by decide⟩,⟨13253, by decide⟩,⟨13254, by decide⟩]
def part3 : List (Fin 77381) := [⟨13255, by decide⟩,⟨13256, by decide⟩,⟨13257, by decide⟩,⟨13258, by decide⟩,⟨13259, by decide⟩,⟨13260, by decide⟩,⟨13261, by decide⟩,⟨13262, by decide⟩,⟨13263, by decide⟩,⟨13264, by decide⟩,⟨13265, by decide⟩,⟨13266, by decide⟩,⟨13267, by decide⟩,⟨13268, by decide⟩,⟨13269, by decide⟩,⟨13270, by decide⟩]
def part4 : List (Fin 77381) := [⟨13271, by decide⟩,⟨13272, by decide⟩,⟨13273, by decide⟩,⟨13274, by decide⟩,⟨13275, by decide⟩,⟨13276, by decide⟩,⟨13277, by decide⟩,⟨13278, by decide⟩,⟨13279, by decide⟩,⟨13280, by decide⟩,⟨13281, by decide⟩,⟨13282, by decide⟩,⟨13283, by decide⟩,⟨13284, by decide⟩,⟨13285, by decide⟩,⟨13286, by decide⟩]
def part5 : List (Fin 77381) := [⟨13287, by decide⟩,⟨13288, by decide⟩,⟨13289, by decide⟩,⟨13290, by decide⟩,⟨13291, by decide⟩,⟨13292, by decide⟩,⟨13293, by decide⟩,⟨13294, by decide⟩,⟨13295, by decide⟩,⟨13296, by decide⟩,⟨13297, by decide⟩,⟨13298, by decide⟩,⟨13299, by decide⟩,⟨13300, by decide⟩,⟨13301, by decide⟩,⟨13302, by decide⟩]
def part6 : List (Fin 77381) := [⟨13303, by decide⟩,⟨13304, by decide⟩,⟨13305, by decide⟩,⟨13306, by decide⟩,⟨13307, by decide⟩,⟨13308, by decide⟩,⟨13309, by decide⟩,⟨13310, by decide⟩,⟨13311, by decide⟩,⟨13312, by decide⟩,⟨13313, by decide⟩,⟨13314, by decide⟩,⟨13315, by decide⟩,⟨13316, by decide⟩,⟨13317, by decide⟩,⟨13318, by decide⟩]
def part7 : List (Fin 77381) := [⟨13319, by decide⟩,⟨13320, by decide⟩,⟨13321, by decide⟩,⟨13322, by decide⟩,⟨13323, by decide⟩,⟨13324, by decide⟩,⟨13325, by decide⟩,⟨13326, by decide⟩,⟨13327, by decide⟩,⟨13328, by decide⟩,⟨13329, by decide⟩,⟨13330, by decide⟩,⟨13331, by decide⟩,⟨13332, by decide⟩,⟨13333, by decide⟩,⟨13334, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13207 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13207 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13207
