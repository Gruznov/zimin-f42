import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18315`: IDs 18315 … 18442

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18315 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18315
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18315, by decide⟩,⟨18316, by decide⟩,⟨18317, by decide⟩,⟨18318, by decide⟩,⟨18319, by decide⟩,⟨18320, by decide⟩,⟨18321, by decide⟩,⟨18322, by decide⟩,⟨18323, by decide⟩,⟨18324, by decide⟩,⟨18325, by decide⟩,⟨18326, by decide⟩,⟨18327, by decide⟩,⟨18328, by decide⟩,⟨18329, by decide⟩,⟨18330, by decide⟩]
def part1 : List (Fin 77381) := [⟨18331, by decide⟩,⟨18332, by decide⟩,⟨18333, by decide⟩,⟨18334, by decide⟩,⟨18335, by decide⟩,⟨18336, by decide⟩,⟨18337, by decide⟩,⟨18338, by decide⟩,⟨18339, by decide⟩,⟨18340, by decide⟩,⟨18341, by decide⟩,⟨18342, by decide⟩,⟨18343, by decide⟩,⟨18344, by decide⟩,⟨18345, by decide⟩,⟨18346, by decide⟩]
def part2 : List (Fin 77381) := [⟨18347, by decide⟩,⟨18348, by decide⟩,⟨18349, by decide⟩,⟨18350, by decide⟩,⟨18351, by decide⟩,⟨18352, by decide⟩,⟨18353, by decide⟩,⟨18354, by decide⟩,⟨18355, by decide⟩,⟨18356, by decide⟩,⟨18357, by decide⟩,⟨18358, by decide⟩,⟨18359, by decide⟩,⟨18360, by decide⟩,⟨18361, by decide⟩,⟨18362, by decide⟩]
def part3 : List (Fin 77381) := [⟨18363, by decide⟩,⟨18364, by decide⟩,⟨18365, by decide⟩,⟨18366, by decide⟩,⟨18367, by decide⟩,⟨18368, by decide⟩,⟨18369, by decide⟩,⟨18370, by decide⟩,⟨18371, by decide⟩,⟨18372, by decide⟩,⟨18373, by decide⟩,⟨18374, by decide⟩,⟨18375, by decide⟩,⟨18376, by decide⟩,⟨18377, by decide⟩,⟨18378, by decide⟩]
def part4 : List (Fin 77381) := [⟨18379, by decide⟩,⟨18380, by decide⟩,⟨18381, by decide⟩,⟨18382, by decide⟩,⟨18383, by decide⟩,⟨18384, by decide⟩,⟨18385, by decide⟩,⟨18386, by decide⟩,⟨18387, by decide⟩,⟨18388, by decide⟩,⟨18389, by decide⟩,⟨18390, by decide⟩,⟨18391, by decide⟩,⟨18392, by decide⟩,⟨18393, by decide⟩,⟨18394, by decide⟩]
def part5 : List (Fin 77381) := [⟨18395, by decide⟩,⟨18396, by decide⟩,⟨18397, by decide⟩,⟨18398, by decide⟩,⟨18399, by decide⟩,⟨18400, by decide⟩,⟨18401, by decide⟩,⟨18402, by decide⟩,⟨18403, by decide⟩,⟨18404, by decide⟩,⟨18405, by decide⟩,⟨18406, by decide⟩,⟨18407, by decide⟩,⟨18408, by decide⟩,⟨18409, by decide⟩,⟨18410, by decide⟩]
def part6 : List (Fin 77381) := [⟨18411, by decide⟩,⟨18412, by decide⟩,⟨18413, by decide⟩,⟨18414, by decide⟩,⟨18415, by decide⟩,⟨18416, by decide⟩,⟨18417, by decide⟩,⟨18418, by decide⟩,⟨18419, by decide⟩,⟨18420, by decide⟩,⟨18421, by decide⟩,⟨18422, by decide⟩,⟨18423, by decide⟩,⟨18424, by decide⟩,⟨18425, by decide⟩,⟨18426, by decide⟩]
def part7 : List (Fin 77381) := [⟨18427, by decide⟩,⟨18428, by decide⟩,⟨18429, by decide⟩,⟨18430, by decide⟩,⟨18431, by decide⟩,⟨18432, by decide⟩,⟨18433, by decide⟩,⟨18434, by decide⟩,⟨18435, by decide⟩,⟨18436, by decide⟩,⟨18437, by decide⟩,⟨18438, by decide⟩,⟨18439, by decide⟩,⟨18440, by decide⟩,⟨18441, by decide⟩,⟨18442, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18315 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18315 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18315
