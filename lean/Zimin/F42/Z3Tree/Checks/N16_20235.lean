import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20235`: IDs 20235 … 20362

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20235 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20235
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20235, by decide⟩,⟨20236, by decide⟩,⟨20237, by decide⟩,⟨20238, by decide⟩,⟨20239, by decide⟩,⟨20240, by decide⟩,⟨20241, by decide⟩,⟨20242, by decide⟩,⟨20243, by decide⟩,⟨20244, by decide⟩,⟨20245, by decide⟩,⟨20246, by decide⟩,⟨20247, by decide⟩,⟨20248, by decide⟩,⟨20249, by decide⟩,⟨20250, by decide⟩]
def part1 : List (Fin 77381) := [⟨20251, by decide⟩,⟨20252, by decide⟩,⟨20253, by decide⟩,⟨20254, by decide⟩,⟨20255, by decide⟩,⟨20256, by decide⟩,⟨20257, by decide⟩,⟨20258, by decide⟩,⟨20259, by decide⟩,⟨20260, by decide⟩,⟨20261, by decide⟩,⟨20262, by decide⟩,⟨20263, by decide⟩,⟨20264, by decide⟩,⟨20265, by decide⟩,⟨20266, by decide⟩]
def part2 : List (Fin 77381) := [⟨20267, by decide⟩,⟨20268, by decide⟩,⟨20269, by decide⟩,⟨20270, by decide⟩,⟨20271, by decide⟩,⟨20272, by decide⟩,⟨20273, by decide⟩,⟨20274, by decide⟩,⟨20275, by decide⟩,⟨20276, by decide⟩,⟨20277, by decide⟩,⟨20278, by decide⟩,⟨20279, by decide⟩,⟨20280, by decide⟩,⟨20281, by decide⟩,⟨20282, by decide⟩]
def part3 : List (Fin 77381) := [⟨20283, by decide⟩,⟨20284, by decide⟩,⟨20285, by decide⟩,⟨20286, by decide⟩,⟨20287, by decide⟩,⟨20288, by decide⟩,⟨20289, by decide⟩,⟨20290, by decide⟩,⟨20291, by decide⟩,⟨20292, by decide⟩,⟨20293, by decide⟩,⟨20294, by decide⟩,⟨20295, by decide⟩,⟨20296, by decide⟩,⟨20297, by decide⟩,⟨20298, by decide⟩]
def part4 : List (Fin 77381) := [⟨20299, by decide⟩,⟨20300, by decide⟩,⟨20301, by decide⟩,⟨20302, by decide⟩,⟨20303, by decide⟩,⟨20304, by decide⟩,⟨20305, by decide⟩,⟨20306, by decide⟩,⟨20307, by decide⟩,⟨20308, by decide⟩,⟨20309, by decide⟩,⟨20310, by decide⟩,⟨20311, by decide⟩,⟨20312, by decide⟩,⟨20313, by decide⟩,⟨20314, by decide⟩]
def part5 : List (Fin 77381) := [⟨20315, by decide⟩,⟨20316, by decide⟩,⟨20317, by decide⟩,⟨20318, by decide⟩,⟨20319, by decide⟩,⟨20320, by decide⟩,⟨20321, by decide⟩,⟨20322, by decide⟩,⟨20323, by decide⟩,⟨20324, by decide⟩,⟨20325, by decide⟩,⟨20326, by decide⟩,⟨20327, by decide⟩,⟨20328, by decide⟩,⟨20329, by decide⟩,⟨20330, by decide⟩]
def part6 : List (Fin 77381) := [⟨20331, by decide⟩,⟨20332, by decide⟩,⟨20333, by decide⟩,⟨20334, by decide⟩,⟨20335, by decide⟩,⟨20336, by decide⟩,⟨20337, by decide⟩,⟨20338, by decide⟩,⟨20339, by decide⟩,⟨20340, by decide⟩,⟨20341, by decide⟩,⟨20342, by decide⟩,⟨20343, by decide⟩,⟨20344, by decide⟩,⟨20345, by decide⟩,⟨20346, by decide⟩]
def part7 : List (Fin 77381) := [⟨20347, by decide⟩,⟨20348, by decide⟩,⟨20349, by decide⟩,⟨20350, by decide⟩,⟨20351, by decide⟩,⟨20352, by decide⟩,⟨20353, by decide⟩,⟨20354, by decide⟩,⟨20355, by decide⟩,⟨20356, by decide⟩,⟨20357, by decide⟩,⟨20358, by decide⟩,⟨20359, by decide⟩,⟨20360, by decide⟩,⟨20361, by decide⟩,⟨20362, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20235 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20235 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20235
