import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47315`: IDs 47315 … 47442

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47315 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47315
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47315, by decide⟩,⟨47316, by decide⟩,⟨47317, by decide⟩,⟨47318, by decide⟩,⟨47319, by decide⟩,⟨47320, by decide⟩,⟨47321, by decide⟩,⟨47322, by decide⟩,⟨47323, by decide⟩,⟨47324, by decide⟩,⟨47325, by decide⟩,⟨47326, by decide⟩,⟨47327, by decide⟩,⟨47328, by decide⟩,⟨47329, by decide⟩,⟨47330, by decide⟩]
def part1 : List (Fin 77381) := [⟨47331, by decide⟩,⟨47332, by decide⟩,⟨47333, by decide⟩,⟨47334, by decide⟩,⟨47335, by decide⟩,⟨47336, by decide⟩,⟨47337, by decide⟩,⟨47338, by decide⟩,⟨47339, by decide⟩,⟨47340, by decide⟩,⟨47341, by decide⟩,⟨47342, by decide⟩,⟨47343, by decide⟩,⟨47344, by decide⟩,⟨47345, by decide⟩,⟨47346, by decide⟩]
def part2 : List (Fin 77381) := [⟨47347, by decide⟩,⟨47348, by decide⟩,⟨47349, by decide⟩,⟨47350, by decide⟩,⟨47351, by decide⟩,⟨47352, by decide⟩,⟨47353, by decide⟩,⟨47354, by decide⟩,⟨47355, by decide⟩,⟨47356, by decide⟩,⟨47357, by decide⟩,⟨47358, by decide⟩,⟨47359, by decide⟩,⟨47360, by decide⟩,⟨47361, by decide⟩,⟨47362, by decide⟩]
def part3 : List (Fin 77381) := [⟨47363, by decide⟩,⟨47364, by decide⟩,⟨47365, by decide⟩,⟨47366, by decide⟩,⟨47367, by decide⟩,⟨47368, by decide⟩,⟨47369, by decide⟩,⟨47370, by decide⟩,⟨47371, by decide⟩,⟨47372, by decide⟩,⟨47373, by decide⟩,⟨47374, by decide⟩,⟨47375, by decide⟩,⟨47376, by decide⟩,⟨47377, by decide⟩,⟨47378, by decide⟩]
def part4 : List (Fin 77381) := [⟨47379, by decide⟩,⟨47380, by decide⟩,⟨47381, by decide⟩,⟨47382, by decide⟩,⟨47383, by decide⟩,⟨47384, by decide⟩,⟨47385, by decide⟩,⟨47386, by decide⟩,⟨47387, by decide⟩,⟨47388, by decide⟩,⟨47389, by decide⟩,⟨47390, by decide⟩,⟨47391, by decide⟩,⟨47392, by decide⟩,⟨47393, by decide⟩,⟨47394, by decide⟩]
def part5 : List (Fin 77381) := [⟨47395, by decide⟩,⟨47396, by decide⟩,⟨47397, by decide⟩,⟨47398, by decide⟩,⟨47399, by decide⟩,⟨47400, by decide⟩,⟨47401, by decide⟩,⟨47402, by decide⟩,⟨47403, by decide⟩,⟨47404, by decide⟩,⟨47405, by decide⟩,⟨47406, by decide⟩,⟨47407, by decide⟩,⟨47408, by decide⟩,⟨47409, by decide⟩,⟨47410, by decide⟩]
def part6 : List (Fin 77381) := [⟨47411, by decide⟩,⟨47412, by decide⟩,⟨47413, by decide⟩,⟨47414, by decide⟩,⟨47415, by decide⟩,⟨47416, by decide⟩,⟨47417, by decide⟩,⟨47418, by decide⟩,⟨47419, by decide⟩,⟨47420, by decide⟩,⟨47421, by decide⟩,⟨47422, by decide⟩,⟨47423, by decide⟩,⟨47424, by decide⟩,⟨47425, by decide⟩,⟨47426, by decide⟩]
def part7 : List (Fin 77381) := [⟨47427, by decide⟩,⟨47428, by decide⟩,⟨47429, by decide⟩,⟨47430, by decide⟩,⟨47431, by decide⟩,⟨47432, by decide⟩,⟨47433, by decide⟩,⟨47434, by decide⟩,⟨47435, by decide⟩,⟨47436, by decide⟩,⟨47437, by decide⟩,⟨47438, by decide⟩,⟨47439, by decide⟩,⟨47440, by decide⟩,⟨47441, by decide⟩,⟨47442, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47315 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47315 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47315
