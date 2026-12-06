import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05243`: IDs 5243 … 5370

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5243 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05243
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5243, by decide⟩,⟨5244, by decide⟩,⟨5245, by decide⟩,⟨5246, by decide⟩,⟨5247, by decide⟩,⟨5248, by decide⟩,⟨5249, by decide⟩,⟨5250, by decide⟩,⟨5251, by decide⟩,⟨5252, by decide⟩,⟨5253, by decide⟩,⟨5254, by decide⟩,⟨5255, by decide⟩,⟨5256, by decide⟩,⟨5257, by decide⟩,⟨5258, by decide⟩]
def part1 : List (Fin 77381) := [⟨5259, by decide⟩,⟨5260, by decide⟩,⟨5261, by decide⟩,⟨5262, by decide⟩,⟨5263, by decide⟩,⟨5264, by decide⟩,⟨5265, by decide⟩,⟨5266, by decide⟩,⟨5267, by decide⟩,⟨5268, by decide⟩,⟨5269, by decide⟩,⟨5270, by decide⟩,⟨5271, by decide⟩,⟨5272, by decide⟩,⟨5273, by decide⟩,⟨5274, by decide⟩]
def part2 : List (Fin 77381) := [⟨5275, by decide⟩,⟨5276, by decide⟩,⟨5277, by decide⟩,⟨5278, by decide⟩,⟨5279, by decide⟩,⟨5280, by decide⟩,⟨5281, by decide⟩,⟨5282, by decide⟩,⟨5283, by decide⟩,⟨5284, by decide⟩,⟨5285, by decide⟩,⟨5286, by decide⟩,⟨5287, by decide⟩,⟨5288, by decide⟩,⟨5289, by decide⟩,⟨5290, by decide⟩]
def part3 : List (Fin 77381) := [⟨5291, by decide⟩,⟨5292, by decide⟩,⟨5293, by decide⟩,⟨5294, by decide⟩,⟨5295, by decide⟩,⟨5296, by decide⟩,⟨5297, by decide⟩,⟨5298, by decide⟩,⟨5299, by decide⟩,⟨5300, by decide⟩,⟨5301, by decide⟩,⟨5302, by decide⟩,⟨5303, by decide⟩,⟨5304, by decide⟩,⟨5305, by decide⟩,⟨5306, by decide⟩]
def part4 : List (Fin 77381) := [⟨5307, by decide⟩,⟨5308, by decide⟩,⟨5309, by decide⟩,⟨5310, by decide⟩,⟨5311, by decide⟩,⟨5312, by decide⟩,⟨5313, by decide⟩,⟨5314, by decide⟩,⟨5315, by decide⟩,⟨5316, by decide⟩,⟨5317, by decide⟩,⟨5318, by decide⟩,⟨5319, by decide⟩,⟨5320, by decide⟩,⟨5321, by decide⟩,⟨5322, by decide⟩]
def part5 : List (Fin 77381) := [⟨5323, by decide⟩,⟨5324, by decide⟩,⟨5325, by decide⟩,⟨5326, by decide⟩,⟨5327, by decide⟩,⟨5328, by decide⟩,⟨5329, by decide⟩,⟨5330, by decide⟩,⟨5331, by decide⟩,⟨5332, by decide⟩,⟨5333, by decide⟩,⟨5334, by decide⟩,⟨5335, by decide⟩,⟨5336, by decide⟩,⟨5337, by decide⟩,⟨5338, by decide⟩]
def part6 : List (Fin 77381) := [⟨5339, by decide⟩,⟨5340, by decide⟩,⟨5341, by decide⟩,⟨5342, by decide⟩,⟨5343, by decide⟩,⟨5344, by decide⟩,⟨5345, by decide⟩,⟨5346, by decide⟩,⟨5347, by decide⟩,⟨5348, by decide⟩,⟨5349, by decide⟩,⟨5350, by decide⟩,⟨5351, by decide⟩,⟨5352, by decide⟩,⟨5353, by decide⟩,⟨5354, by decide⟩]
def part7 : List (Fin 77381) := [⟨5355, by decide⟩,⟨5356, by decide⟩,⟨5357, by decide⟩,⟨5358, by decide⟩,⟨5359, by decide⟩,⟨5360, by decide⟩,⟨5361, by decide⟩,⟨5362, by decide⟩,⟨5363, by decide⟩,⟨5364, by decide⟩,⟨5365, by decide⟩,⟨5366, by decide⟩,⟨5367, by decide⟩,⟨5368, by decide⟩,⟨5369, by decide⟩,⟨5370, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5243 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5243 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05243
