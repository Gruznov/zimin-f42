import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65347`: IDs 65347 … 65474

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65347 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65347
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65347, by decide⟩,⟨65348, by decide⟩,⟨65349, by decide⟩,⟨65350, by decide⟩,⟨65351, by decide⟩,⟨65352, by decide⟩,⟨65353, by decide⟩,⟨65354, by decide⟩,⟨65355, by decide⟩,⟨65356, by decide⟩,⟨65357, by decide⟩,⟨65358, by decide⟩,⟨65359, by decide⟩,⟨65360, by decide⟩,⟨65361, by decide⟩,⟨65362, by decide⟩]
def part1 : List (Fin 77381) := [⟨65363, by decide⟩,⟨65364, by decide⟩,⟨65365, by decide⟩,⟨65366, by decide⟩,⟨65367, by decide⟩,⟨65368, by decide⟩,⟨65369, by decide⟩,⟨65370, by decide⟩,⟨65371, by decide⟩,⟨65372, by decide⟩,⟨65373, by decide⟩,⟨65374, by decide⟩,⟨65375, by decide⟩,⟨65376, by decide⟩,⟨65377, by decide⟩,⟨65378, by decide⟩]
def part2 : List (Fin 77381) := [⟨65379, by decide⟩,⟨65380, by decide⟩,⟨65381, by decide⟩,⟨65382, by decide⟩,⟨65383, by decide⟩,⟨65384, by decide⟩,⟨65385, by decide⟩,⟨65386, by decide⟩,⟨65387, by decide⟩,⟨65388, by decide⟩,⟨65389, by decide⟩,⟨65390, by decide⟩,⟨65391, by decide⟩,⟨65392, by decide⟩,⟨65393, by decide⟩,⟨65394, by decide⟩]
def part3 : List (Fin 77381) := [⟨65395, by decide⟩,⟨65396, by decide⟩,⟨65397, by decide⟩,⟨65398, by decide⟩,⟨65399, by decide⟩,⟨65400, by decide⟩,⟨65401, by decide⟩,⟨65402, by decide⟩,⟨65403, by decide⟩,⟨65404, by decide⟩,⟨65405, by decide⟩,⟨65406, by decide⟩,⟨65407, by decide⟩,⟨65408, by decide⟩,⟨65409, by decide⟩,⟨65410, by decide⟩]
def part4 : List (Fin 77381) := [⟨65411, by decide⟩,⟨65412, by decide⟩,⟨65413, by decide⟩,⟨65414, by decide⟩,⟨65415, by decide⟩,⟨65416, by decide⟩,⟨65417, by decide⟩,⟨65418, by decide⟩,⟨65419, by decide⟩,⟨65420, by decide⟩,⟨65421, by decide⟩,⟨65422, by decide⟩,⟨65423, by decide⟩,⟨65424, by decide⟩,⟨65425, by decide⟩,⟨65426, by decide⟩]
def part5 : List (Fin 77381) := [⟨65427, by decide⟩,⟨65428, by decide⟩,⟨65429, by decide⟩,⟨65430, by decide⟩,⟨65431, by decide⟩,⟨65432, by decide⟩,⟨65433, by decide⟩,⟨65434, by decide⟩,⟨65435, by decide⟩,⟨65436, by decide⟩,⟨65437, by decide⟩,⟨65438, by decide⟩,⟨65439, by decide⟩,⟨65440, by decide⟩,⟨65441, by decide⟩,⟨65442, by decide⟩]
def part6 : List (Fin 77381) := [⟨65443, by decide⟩,⟨65444, by decide⟩,⟨65445, by decide⟩,⟨65446, by decide⟩,⟨65447, by decide⟩,⟨65448, by decide⟩,⟨65449, by decide⟩,⟨65450, by decide⟩,⟨65451, by decide⟩,⟨65452, by decide⟩,⟨65453, by decide⟩,⟨65454, by decide⟩,⟨65455, by decide⟩,⟨65456, by decide⟩,⟨65457, by decide⟩,⟨65458, by decide⟩]
def part7 : List (Fin 77381) := [⟨65459, by decide⟩,⟨65460, by decide⟩,⟨65461, by decide⟩,⟨65462, by decide⟩,⟨65463, by decide⟩,⟨65464, by decide⟩,⟨65465, by decide⟩,⟨65466, by decide⟩,⟨65467, by decide⟩,⟨65468, by decide⟩,⟨65469, by decide⟩,⟨65470, by decide⟩,⟨65471, by decide⟩,⟨65472, by decide⟩,⟨65473, by decide⟩,⟨65474, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65347 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65347 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65347
