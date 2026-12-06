import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43299`: IDs 43299 … 43426

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43299 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43299
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43299, by decide⟩,⟨43300, by decide⟩,⟨43301, by decide⟩,⟨43302, by decide⟩,⟨43303, by decide⟩,⟨43304, by decide⟩,⟨43305, by decide⟩,⟨43306, by decide⟩,⟨43307, by decide⟩,⟨43308, by decide⟩,⟨43309, by decide⟩,⟨43310, by decide⟩,⟨43311, by decide⟩,⟨43312, by decide⟩,⟨43313, by decide⟩,⟨43314, by decide⟩]
def part1 : List (Fin 77381) := [⟨43315, by decide⟩,⟨43316, by decide⟩,⟨43317, by decide⟩,⟨43318, by decide⟩,⟨43319, by decide⟩,⟨43320, by decide⟩,⟨43321, by decide⟩,⟨43322, by decide⟩,⟨43323, by decide⟩,⟨43324, by decide⟩,⟨43325, by decide⟩,⟨43326, by decide⟩,⟨43327, by decide⟩,⟨43328, by decide⟩,⟨43329, by decide⟩,⟨43330, by decide⟩]
def part2 : List (Fin 77381) := [⟨43331, by decide⟩,⟨43332, by decide⟩,⟨43333, by decide⟩,⟨43334, by decide⟩,⟨43335, by decide⟩,⟨43336, by decide⟩,⟨43337, by decide⟩,⟨43338, by decide⟩,⟨43339, by decide⟩,⟨43340, by decide⟩,⟨43341, by decide⟩,⟨43342, by decide⟩,⟨43343, by decide⟩,⟨43344, by decide⟩,⟨43345, by decide⟩,⟨43346, by decide⟩]
def part3 : List (Fin 77381) := [⟨43347, by decide⟩,⟨43348, by decide⟩,⟨43349, by decide⟩,⟨43350, by decide⟩,⟨43351, by decide⟩,⟨43352, by decide⟩,⟨43353, by decide⟩,⟨43354, by decide⟩,⟨43355, by decide⟩,⟨43356, by decide⟩,⟨43357, by decide⟩,⟨43358, by decide⟩,⟨43359, by decide⟩,⟨43360, by decide⟩,⟨43361, by decide⟩,⟨43362, by decide⟩]
def part4 : List (Fin 77381) := [⟨43363, by decide⟩,⟨43364, by decide⟩,⟨43365, by decide⟩,⟨43366, by decide⟩,⟨43367, by decide⟩,⟨43368, by decide⟩,⟨43369, by decide⟩,⟨43370, by decide⟩,⟨43371, by decide⟩,⟨43372, by decide⟩,⟨43373, by decide⟩,⟨43374, by decide⟩,⟨43375, by decide⟩,⟨43376, by decide⟩,⟨43377, by decide⟩,⟨43378, by decide⟩]
def part5 : List (Fin 77381) := [⟨43379, by decide⟩,⟨43380, by decide⟩,⟨43381, by decide⟩,⟨43382, by decide⟩,⟨43383, by decide⟩,⟨43384, by decide⟩,⟨43385, by decide⟩,⟨43386, by decide⟩,⟨43387, by decide⟩,⟨43388, by decide⟩,⟨43389, by decide⟩,⟨43390, by decide⟩,⟨43391, by decide⟩,⟨43392, by decide⟩,⟨43393, by decide⟩,⟨43394, by decide⟩]
def part6 : List (Fin 77381) := [⟨43395, by decide⟩,⟨43396, by decide⟩,⟨43397, by decide⟩,⟨43398, by decide⟩,⟨43399, by decide⟩,⟨43400, by decide⟩,⟨43401, by decide⟩,⟨43402, by decide⟩,⟨43403, by decide⟩,⟨43404, by decide⟩,⟨43405, by decide⟩,⟨43406, by decide⟩,⟨43407, by decide⟩,⟨43408, by decide⟩,⟨43409, by decide⟩,⟨43410, by decide⟩]
def part7 : List (Fin 77381) := [⟨43411, by decide⟩,⟨43412, by decide⟩,⟨43413, by decide⟩,⟨43414, by decide⟩,⟨43415, by decide⟩,⟨43416, by decide⟩,⟨43417, by decide⟩,⟨43418, by decide⟩,⟨43419, by decide⟩,⟨43420, by decide⟩,⟨43421, by decide⟩,⟨43422, by decide⟩,⟨43423, by decide⟩,⟨43424, by decide⟩,⟨43425, by decide⟩,⟨43426, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43299 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43299 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43299
