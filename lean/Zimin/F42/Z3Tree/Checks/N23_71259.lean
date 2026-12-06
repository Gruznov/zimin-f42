import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71259`: IDs 71259 … 71386

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71259 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71259
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71259, by decide⟩,⟨71260, by decide⟩,⟨71261, by decide⟩,⟨71262, by decide⟩,⟨71263, by decide⟩,⟨71264, by decide⟩,⟨71265, by decide⟩,⟨71266, by decide⟩,⟨71267, by decide⟩,⟨71268, by decide⟩,⟨71269, by decide⟩,⟨71270, by decide⟩,⟨71271, by decide⟩,⟨71272, by decide⟩,⟨71273, by decide⟩,⟨71274, by decide⟩]
def part1 : List (Fin 77381) := [⟨71275, by decide⟩,⟨71276, by decide⟩,⟨71277, by decide⟩,⟨71278, by decide⟩,⟨71279, by decide⟩,⟨71280, by decide⟩,⟨71281, by decide⟩,⟨71282, by decide⟩,⟨71283, by decide⟩,⟨71284, by decide⟩,⟨71285, by decide⟩,⟨71286, by decide⟩,⟨71287, by decide⟩,⟨71288, by decide⟩,⟨71289, by decide⟩,⟨71290, by decide⟩]
def part2 : List (Fin 77381) := [⟨71291, by decide⟩,⟨71292, by decide⟩,⟨71293, by decide⟩,⟨71294, by decide⟩,⟨71295, by decide⟩,⟨71296, by decide⟩,⟨71297, by decide⟩,⟨71298, by decide⟩,⟨71299, by decide⟩,⟨71300, by decide⟩,⟨71301, by decide⟩,⟨71302, by decide⟩,⟨71303, by decide⟩,⟨71304, by decide⟩,⟨71305, by decide⟩,⟨71306, by decide⟩]
def part3 : List (Fin 77381) := [⟨71307, by decide⟩,⟨71308, by decide⟩,⟨71309, by decide⟩,⟨71310, by decide⟩,⟨71311, by decide⟩,⟨71312, by decide⟩,⟨71313, by decide⟩,⟨71314, by decide⟩,⟨71315, by decide⟩,⟨71316, by decide⟩,⟨71317, by decide⟩,⟨71318, by decide⟩,⟨71319, by decide⟩,⟨71320, by decide⟩,⟨71321, by decide⟩,⟨71322, by decide⟩]
def part4 : List (Fin 77381) := [⟨71323, by decide⟩,⟨71324, by decide⟩,⟨71325, by decide⟩,⟨71326, by decide⟩,⟨71327, by decide⟩,⟨71328, by decide⟩,⟨71329, by decide⟩,⟨71330, by decide⟩,⟨71331, by decide⟩,⟨71332, by decide⟩,⟨71333, by decide⟩,⟨71334, by decide⟩,⟨71335, by decide⟩,⟨71336, by decide⟩,⟨71337, by decide⟩,⟨71338, by decide⟩]
def part5 : List (Fin 77381) := [⟨71339, by decide⟩,⟨71340, by decide⟩,⟨71341, by decide⟩,⟨71342, by decide⟩,⟨71343, by decide⟩,⟨71344, by decide⟩,⟨71345, by decide⟩,⟨71346, by decide⟩,⟨71347, by decide⟩,⟨71348, by decide⟩,⟨71349, by decide⟩,⟨71350, by decide⟩,⟨71351, by decide⟩,⟨71352, by decide⟩,⟨71353, by decide⟩,⟨71354, by decide⟩]
def part6 : List (Fin 77381) := [⟨71355, by decide⟩,⟨71356, by decide⟩,⟨71357, by decide⟩,⟨71358, by decide⟩,⟨71359, by decide⟩,⟨71360, by decide⟩,⟨71361, by decide⟩,⟨71362, by decide⟩,⟨71363, by decide⟩,⟨71364, by decide⟩,⟨71365, by decide⟩,⟨71366, by decide⟩,⟨71367, by decide⟩,⟨71368, by decide⟩,⟨71369, by decide⟩,⟨71370, by decide⟩]
def part7 : List (Fin 77381) := [⟨71371, by decide⟩,⟨71372, by decide⟩,⟨71373, by decide⟩,⟨71374, by decide⟩,⟨71375, by decide⟩,⟨71376, by decide⟩,⟨71377, by decide⟩,⟨71378, by decide⟩,⟨71379, by decide⟩,⟨71380, by decide⟩,⟨71381, by decide⟩,⟨71382, by decide⟩,⟨71383, by decide⟩,⟨71384, by decide⟩,⟨71385, by decide⟩,⟨71386, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71259 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71259 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71259
