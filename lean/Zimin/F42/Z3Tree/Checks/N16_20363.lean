import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20363`: IDs 20363 … 20490

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20363 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20363
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20363, by decide⟩,⟨20364, by decide⟩,⟨20365, by decide⟩,⟨20366, by decide⟩,⟨20367, by decide⟩,⟨20368, by decide⟩,⟨20369, by decide⟩,⟨20370, by decide⟩,⟨20371, by decide⟩,⟨20372, by decide⟩,⟨20373, by decide⟩,⟨20374, by decide⟩,⟨20375, by decide⟩,⟨20376, by decide⟩,⟨20377, by decide⟩,⟨20378, by decide⟩]
def part1 : List (Fin 77381) := [⟨20379, by decide⟩,⟨20380, by decide⟩,⟨20381, by decide⟩,⟨20382, by decide⟩,⟨20383, by decide⟩,⟨20384, by decide⟩,⟨20385, by decide⟩,⟨20386, by decide⟩,⟨20387, by decide⟩,⟨20388, by decide⟩,⟨20389, by decide⟩,⟨20390, by decide⟩,⟨20391, by decide⟩,⟨20392, by decide⟩,⟨20393, by decide⟩,⟨20394, by decide⟩]
def part2 : List (Fin 77381) := [⟨20395, by decide⟩,⟨20396, by decide⟩,⟨20397, by decide⟩,⟨20398, by decide⟩,⟨20399, by decide⟩,⟨20400, by decide⟩,⟨20401, by decide⟩,⟨20402, by decide⟩,⟨20403, by decide⟩,⟨20404, by decide⟩,⟨20405, by decide⟩,⟨20406, by decide⟩,⟨20407, by decide⟩,⟨20408, by decide⟩,⟨20409, by decide⟩,⟨20410, by decide⟩]
def part3 : List (Fin 77381) := [⟨20411, by decide⟩,⟨20412, by decide⟩,⟨20413, by decide⟩,⟨20414, by decide⟩,⟨20415, by decide⟩,⟨20416, by decide⟩,⟨20417, by decide⟩,⟨20418, by decide⟩,⟨20419, by decide⟩,⟨20420, by decide⟩,⟨20421, by decide⟩,⟨20422, by decide⟩,⟨20423, by decide⟩,⟨20424, by decide⟩,⟨20425, by decide⟩,⟨20426, by decide⟩]
def part4 : List (Fin 77381) := [⟨20427, by decide⟩,⟨20428, by decide⟩,⟨20429, by decide⟩,⟨20430, by decide⟩,⟨20431, by decide⟩,⟨20432, by decide⟩,⟨20433, by decide⟩,⟨20434, by decide⟩,⟨20435, by decide⟩,⟨20436, by decide⟩,⟨20437, by decide⟩,⟨20438, by decide⟩,⟨20439, by decide⟩,⟨20440, by decide⟩,⟨20441, by decide⟩,⟨20442, by decide⟩]
def part5 : List (Fin 77381) := [⟨20443, by decide⟩,⟨20444, by decide⟩,⟨20445, by decide⟩,⟨20446, by decide⟩,⟨20447, by decide⟩,⟨20448, by decide⟩,⟨20449, by decide⟩,⟨20450, by decide⟩,⟨20451, by decide⟩,⟨20452, by decide⟩,⟨20453, by decide⟩,⟨20454, by decide⟩,⟨20455, by decide⟩,⟨20456, by decide⟩,⟨20457, by decide⟩,⟨20458, by decide⟩]
def part6 : List (Fin 77381) := [⟨20459, by decide⟩,⟨20460, by decide⟩,⟨20461, by decide⟩,⟨20462, by decide⟩,⟨20463, by decide⟩,⟨20464, by decide⟩,⟨20465, by decide⟩,⟨20466, by decide⟩,⟨20467, by decide⟩,⟨20468, by decide⟩,⟨20469, by decide⟩,⟨20470, by decide⟩,⟨20471, by decide⟩,⟨20472, by decide⟩,⟨20473, by decide⟩,⟨20474, by decide⟩]
def part7 : List (Fin 77381) := [⟨20475, by decide⟩,⟨20476, by decide⟩,⟨20477, by decide⟩,⟨20478, by decide⟩,⟨20479, by decide⟩,⟨20480, by decide⟩,⟨20481, by decide⟩,⟨20482, by decide⟩,⟨20483, by decide⟩,⟨20484, by decide⟩,⟨20485, by decide⟩,⟨20486, by decide⟩,⟨20487, by decide⟩,⟨20488, by decide⟩,⟨20489, by decide⟩,⟨20490, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20363 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20363 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20363
