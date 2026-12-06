import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19339`: IDs 19339 … 19466

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19339 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19339
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19339, by decide⟩,⟨19340, by decide⟩,⟨19341, by decide⟩,⟨19342, by decide⟩,⟨19343, by decide⟩,⟨19344, by decide⟩,⟨19345, by decide⟩,⟨19346, by decide⟩,⟨19347, by decide⟩,⟨19348, by decide⟩,⟨19349, by decide⟩,⟨19350, by decide⟩,⟨19351, by decide⟩,⟨19352, by decide⟩,⟨19353, by decide⟩,⟨19354, by decide⟩]
def part1 : List (Fin 77381) := [⟨19355, by decide⟩,⟨19356, by decide⟩,⟨19357, by decide⟩,⟨19358, by decide⟩,⟨19359, by decide⟩,⟨19360, by decide⟩,⟨19361, by decide⟩,⟨19362, by decide⟩,⟨19363, by decide⟩,⟨19364, by decide⟩,⟨19365, by decide⟩,⟨19366, by decide⟩,⟨19367, by decide⟩,⟨19368, by decide⟩,⟨19369, by decide⟩,⟨19370, by decide⟩]
def part2 : List (Fin 77381) := [⟨19371, by decide⟩,⟨19372, by decide⟩,⟨19373, by decide⟩,⟨19374, by decide⟩,⟨19375, by decide⟩,⟨19376, by decide⟩,⟨19377, by decide⟩,⟨19378, by decide⟩,⟨19379, by decide⟩,⟨19380, by decide⟩,⟨19381, by decide⟩,⟨19382, by decide⟩,⟨19383, by decide⟩,⟨19384, by decide⟩,⟨19385, by decide⟩,⟨19386, by decide⟩]
def part3 : List (Fin 77381) := [⟨19387, by decide⟩,⟨19388, by decide⟩,⟨19389, by decide⟩,⟨19390, by decide⟩,⟨19391, by decide⟩,⟨19392, by decide⟩,⟨19393, by decide⟩,⟨19394, by decide⟩,⟨19395, by decide⟩,⟨19396, by decide⟩,⟨19397, by decide⟩,⟨19398, by decide⟩,⟨19399, by decide⟩,⟨19400, by decide⟩,⟨19401, by decide⟩,⟨19402, by decide⟩]
def part4 : List (Fin 77381) := [⟨19403, by decide⟩,⟨19404, by decide⟩,⟨19405, by decide⟩,⟨19406, by decide⟩,⟨19407, by decide⟩,⟨19408, by decide⟩,⟨19409, by decide⟩,⟨19410, by decide⟩,⟨19411, by decide⟩,⟨19412, by decide⟩,⟨19413, by decide⟩,⟨19414, by decide⟩,⟨19415, by decide⟩,⟨19416, by decide⟩,⟨19417, by decide⟩,⟨19418, by decide⟩]
def part5 : List (Fin 77381) := [⟨19419, by decide⟩,⟨19420, by decide⟩,⟨19421, by decide⟩,⟨19422, by decide⟩,⟨19423, by decide⟩,⟨19424, by decide⟩,⟨19425, by decide⟩,⟨19426, by decide⟩,⟨19427, by decide⟩,⟨19428, by decide⟩,⟨19429, by decide⟩,⟨19430, by decide⟩,⟨19431, by decide⟩,⟨19432, by decide⟩,⟨19433, by decide⟩,⟨19434, by decide⟩]
def part6 : List (Fin 77381) := [⟨19435, by decide⟩,⟨19436, by decide⟩,⟨19437, by decide⟩,⟨19438, by decide⟩,⟨19439, by decide⟩,⟨19440, by decide⟩,⟨19441, by decide⟩,⟨19442, by decide⟩,⟨19443, by decide⟩,⟨19444, by decide⟩,⟨19445, by decide⟩,⟨19446, by decide⟩,⟨19447, by decide⟩,⟨19448, by decide⟩,⟨19449, by decide⟩,⟨19450, by decide⟩]
def part7 : List (Fin 77381) := [⟨19451, by decide⟩,⟨19452, by decide⟩,⟨19453, by decide⟩,⟨19454, by decide⟩,⟨19455, by decide⟩,⟨19456, by decide⟩,⟨19457, by decide⟩,⟨19458, by decide⟩,⟨19459, by decide⟩,⟨19460, by decide⟩,⟨19461, by decide⟩,⟨19462, by decide⟩,⟨19463, by decide⟩,⟨19464, by decide⟩,⟨19465, by decide⟩,⟨19466, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19339 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19339 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19339
