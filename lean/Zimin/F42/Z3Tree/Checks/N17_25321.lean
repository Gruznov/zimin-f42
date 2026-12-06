import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25321`: IDs 25321 … 25448

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25321 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25321
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25321, by decide⟩,⟨25322, by decide⟩,⟨25323, by decide⟩,⟨25324, by decide⟩,⟨25325, by decide⟩,⟨25326, by decide⟩,⟨25327, by decide⟩,⟨25328, by decide⟩,⟨25329, by decide⟩,⟨25330, by decide⟩,⟨25331, by decide⟩,⟨25332, by decide⟩,⟨25333, by decide⟩,⟨25334, by decide⟩,⟨25335, by decide⟩,⟨25336, by decide⟩]
def part1 : List (Fin 77381) := [⟨25337, by decide⟩,⟨25338, by decide⟩,⟨25339, by decide⟩,⟨25340, by decide⟩,⟨25341, by decide⟩,⟨25342, by decide⟩,⟨25343, by decide⟩,⟨25344, by decide⟩,⟨25345, by decide⟩,⟨25346, by decide⟩,⟨25347, by decide⟩,⟨25348, by decide⟩,⟨25349, by decide⟩,⟨25350, by decide⟩,⟨25351, by decide⟩,⟨25352, by decide⟩]
def part2 : List (Fin 77381) := [⟨25353, by decide⟩,⟨25354, by decide⟩,⟨25355, by decide⟩,⟨25356, by decide⟩,⟨25357, by decide⟩,⟨25358, by decide⟩,⟨25359, by decide⟩,⟨25360, by decide⟩,⟨25361, by decide⟩,⟨25362, by decide⟩,⟨25363, by decide⟩,⟨25364, by decide⟩,⟨25365, by decide⟩,⟨25366, by decide⟩,⟨25367, by decide⟩,⟨25368, by decide⟩]
def part3 : List (Fin 77381) := [⟨25369, by decide⟩,⟨25370, by decide⟩,⟨25371, by decide⟩,⟨25372, by decide⟩,⟨25373, by decide⟩,⟨25374, by decide⟩,⟨25375, by decide⟩,⟨25376, by decide⟩,⟨25377, by decide⟩,⟨25378, by decide⟩,⟨25379, by decide⟩,⟨25380, by decide⟩,⟨25381, by decide⟩,⟨25382, by decide⟩,⟨25383, by decide⟩,⟨25384, by decide⟩]
def part4 : List (Fin 77381) := [⟨25385, by decide⟩,⟨25386, by decide⟩,⟨25387, by decide⟩,⟨25388, by decide⟩,⟨25389, by decide⟩,⟨25390, by decide⟩,⟨25391, by decide⟩,⟨25392, by decide⟩,⟨25393, by decide⟩,⟨25394, by decide⟩,⟨25395, by decide⟩,⟨25396, by decide⟩,⟨25397, by decide⟩,⟨25398, by decide⟩,⟨25399, by decide⟩,⟨25400, by decide⟩]
def part5 : List (Fin 77381) := [⟨25401, by decide⟩,⟨25402, by decide⟩,⟨25403, by decide⟩,⟨25404, by decide⟩,⟨25405, by decide⟩,⟨25406, by decide⟩,⟨25407, by decide⟩,⟨25408, by decide⟩,⟨25409, by decide⟩,⟨25410, by decide⟩,⟨25411, by decide⟩,⟨25412, by decide⟩,⟨25413, by decide⟩,⟨25414, by decide⟩,⟨25415, by decide⟩,⟨25416, by decide⟩]
def part6 : List (Fin 77381) := [⟨25417, by decide⟩,⟨25418, by decide⟩,⟨25419, by decide⟩,⟨25420, by decide⟩,⟨25421, by decide⟩,⟨25422, by decide⟩,⟨25423, by decide⟩,⟨25424, by decide⟩,⟨25425, by decide⟩,⟨25426, by decide⟩,⟨25427, by decide⟩,⟨25428, by decide⟩,⟨25429, by decide⟩,⟨25430, by decide⟩,⟨25431, by decide⟩,⟨25432, by decide⟩]
def part7 : List (Fin 77381) := [⟨25433, by decide⟩,⟨25434, by decide⟩,⟨25435, by decide⟩,⟨25436, by decide⟩,⟨25437, by decide⟩,⟨25438, by decide⟩,⟨25439, by decide⟩,⟨25440, by decide⟩,⟨25441, by decide⟩,⟨25442, by decide⟩,⟨25443, by decide⟩,⟨25444, by decide⟩,⟨25445, by decide⟩,⟨25446, by decide⟩,⟨25447, by decide⟩,⟨25448, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25321 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25321 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25321
