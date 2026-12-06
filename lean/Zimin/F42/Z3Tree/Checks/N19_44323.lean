import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44323`: IDs 44323 … 44450

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44323 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44323
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44323, by decide⟩,⟨44324, by decide⟩,⟨44325, by decide⟩,⟨44326, by decide⟩,⟨44327, by decide⟩,⟨44328, by decide⟩,⟨44329, by decide⟩,⟨44330, by decide⟩,⟨44331, by decide⟩,⟨44332, by decide⟩,⟨44333, by decide⟩,⟨44334, by decide⟩,⟨44335, by decide⟩,⟨44336, by decide⟩,⟨44337, by decide⟩,⟨44338, by decide⟩]
def part1 : List (Fin 77381) := [⟨44339, by decide⟩,⟨44340, by decide⟩,⟨44341, by decide⟩,⟨44342, by decide⟩,⟨44343, by decide⟩,⟨44344, by decide⟩,⟨44345, by decide⟩,⟨44346, by decide⟩,⟨44347, by decide⟩,⟨44348, by decide⟩,⟨44349, by decide⟩,⟨44350, by decide⟩,⟨44351, by decide⟩,⟨44352, by decide⟩,⟨44353, by decide⟩,⟨44354, by decide⟩]
def part2 : List (Fin 77381) := [⟨44355, by decide⟩,⟨44356, by decide⟩,⟨44357, by decide⟩,⟨44358, by decide⟩,⟨44359, by decide⟩,⟨44360, by decide⟩,⟨44361, by decide⟩,⟨44362, by decide⟩,⟨44363, by decide⟩,⟨44364, by decide⟩,⟨44365, by decide⟩,⟨44366, by decide⟩,⟨44367, by decide⟩,⟨44368, by decide⟩,⟨44369, by decide⟩,⟨44370, by decide⟩]
def part3 : List (Fin 77381) := [⟨44371, by decide⟩,⟨44372, by decide⟩,⟨44373, by decide⟩,⟨44374, by decide⟩,⟨44375, by decide⟩,⟨44376, by decide⟩,⟨44377, by decide⟩,⟨44378, by decide⟩,⟨44379, by decide⟩,⟨44380, by decide⟩,⟨44381, by decide⟩,⟨44382, by decide⟩,⟨44383, by decide⟩,⟨44384, by decide⟩,⟨44385, by decide⟩,⟨44386, by decide⟩]
def part4 : List (Fin 77381) := [⟨44387, by decide⟩,⟨44388, by decide⟩,⟨44389, by decide⟩,⟨44390, by decide⟩,⟨44391, by decide⟩,⟨44392, by decide⟩,⟨44393, by decide⟩,⟨44394, by decide⟩,⟨44395, by decide⟩,⟨44396, by decide⟩,⟨44397, by decide⟩,⟨44398, by decide⟩,⟨44399, by decide⟩,⟨44400, by decide⟩,⟨44401, by decide⟩,⟨44402, by decide⟩]
def part5 : List (Fin 77381) := [⟨44403, by decide⟩,⟨44404, by decide⟩,⟨44405, by decide⟩,⟨44406, by decide⟩,⟨44407, by decide⟩,⟨44408, by decide⟩,⟨44409, by decide⟩,⟨44410, by decide⟩,⟨44411, by decide⟩,⟨44412, by decide⟩,⟨44413, by decide⟩,⟨44414, by decide⟩,⟨44415, by decide⟩,⟨44416, by decide⟩,⟨44417, by decide⟩,⟨44418, by decide⟩]
def part6 : List (Fin 77381) := [⟨44419, by decide⟩,⟨44420, by decide⟩,⟨44421, by decide⟩,⟨44422, by decide⟩,⟨44423, by decide⟩,⟨44424, by decide⟩,⟨44425, by decide⟩,⟨44426, by decide⟩,⟨44427, by decide⟩,⟨44428, by decide⟩,⟨44429, by decide⟩,⟨44430, by decide⟩,⟨44431, by decide⟩,⟨44432, by decide⟩,⟨44433, by decide⟩,⟨44434, by decide⟩]
def part7 : List (Fin 77381) := [⟨44435, by decide⟩,⟨44436, by decide⟩,⟨44437, by decide⟩,⟨44438, by decide⟩,⟨44439, by decide⟩,⟨44440, by decide⟩,⟨44441, by decide⟩,⟨44442, by decide⟩,⟨44443, by decide⟩,⟨44444, by decide⟩,⟨44445, by decide⟩,⟨44446, by decide⟩,⟨44447, by decide⟩,⟨44448, by decide⟩,⟨44449, by decide⟩,⟨44450, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44323 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44323 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44323
