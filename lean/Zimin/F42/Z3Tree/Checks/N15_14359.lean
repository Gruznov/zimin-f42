import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14359`: IDs 14359 … 14486

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14359 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14359
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14359, by decide⟩,⟨14360, by decide⟩,⟨14361, by decide⟩,⟨14362, by decide⟩,⟨14363, by decide⟩,⟨14364, by decide⟩,⟨14365, by decide⟩,⟨14366, by decide⟩,⟨14367, by decide⟩,⟨14368, by decide⟩,⟨14369, by decide⟩,⟨14370, by decide⟩,⟨14371, by decide⟩,⟨14372, by decide⟩,⟨14373, by decide⟩,⟨14374, by decide⟩]
def part1 : List (Fin 77381) := [⟨14375, by decide⟩,⟨14376, by decide⟩,⟨14377, by decide⟩,⟨14378, by decide⟩,⟨14379, by decide⟩,⟨14380, by decide⟩,⟨14381, by decide⟩,⟨14382, by decide⟩,⟨14383, by decide⟩,⟨14384, by decide⟩,⟨14385, by decide⟩,⟨14386, by decide⟩,⟨14387, by decide⟩,⟨14388, by decide⟩,⟨14389, by decide⟩,⟨14390, by decide⟩]
def part2 : List (Fin 77381) := [⟨14391, by decide⟩,⟨14392, by decide⟩,⟨14393, by decide⟩,⟨14394, by decide⟩,⟨14395, by decide⟩,⟨14396, by decide⟩,⟨14397, by decide⟩,⟨14398, by decide⟩,⟨14399, by decide⟩,⟨14400, by decide⟩,⟨14401, by decide⟩,⟨14402, by decide⟩,⟨14403, by decide⟩,⟨14404, by decide⟩,⟨14405, by decide⟩,⟨14406, by decide⟩]
def part3 : List (Fin 77381) := [⟨14407, by decide⟩,⟨14408, by decide⟩,⟨14409, by decide⟩,⟨14410, by decide⟩,⟨14411, by decide⟩,⟨14412, by decide⟩,⟨14413, by decide⟩,⟨14414, by decide⟩,⟨14415, by decide⟩,⟨14416, by decide⟩,⟨14417, by decide⟩,⟨14418, by decide⟩,⟨14419, by decide⟩,⟨14420, by decide⟩,⟨14421, by decide⟩,⟨14422, by decide⟩]
def part4 : List (Fin 77381) := [⟨14423, by decide⟩,⟨14424, by decide⟩,⟨14425, by decide⟩,⟨14426, by decide⟩,⟨14427, by decide⟩,⟨14428, by decide⟩,⟨14429, by decide⟩,⟨14430, by decide⟩,⟨14431, by decide⟩,⟨14432, by decide⟩,⟨14433, by decide⟩,⟨14434, by decide⟩,⟨14435, by decide⟩,⟨14436, by decide⟩,⟨14437, by decide⟩,⟨14438, by decide⟩]
def part5 : List (Fin 77381) := [⟨14439, by decide⟩,⟨14440, by decide⟩,⟨14441, by decide⟩,⟨14442, by decide⟩,⟨14443, by decide⟩,⟨14444, by decide⟩,⟨14445, by decide⟩,⟨14446, by decide⟩,⟨14447, by decide⟩,⟨14448, by decide⟩,⟨14449, by decide⟩,⟨14450, by decide⟩,⟨14451, by decide⟩,⟨14452, by decide⟩,⟨14453, by decide⟩,⟨14454, by decide⟩]
def part6 : List (Fin 77381) := [⟨14455, by decide⟩,⟨14456, by decide⟩,⟨14457, by decide⟩,⟨14458, by decide⟩,⟨14459, by decide⟩,⟨14460, by decide⟩,⟨14461, by decide⟩,⟨14462, by decide⟩,⟨14463, by decide⟩,⟨14464, by decide⟩,⟨14465, by decide⟩,⟨14466, by decide⟩,⟨14467, by decide⟩,⟨14468, by decide⟩,⟨14469, by decide⟩,⟨14470, by decide⟩]
def part7 : List (Fin 77381) := [⟨14471, by decide⟩,⟨14472, by decide⟩,⟨14473, by decide⟩,⟨14474, by decide⟩,⟨14475, by decide⟩,⟨14476, by decide⟩,⟨14477, by decide⟩,⟨14478, by decide⟩,⟨14479, by decide⟩,⟨14480, by decide⟩,⟨14481, by decide⟩,⟨14482, by decide⟩,⟨14483, by decide⟩,⟨14484, by decide⟩,⟨14485, by decide⟩,⟨14486, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14359 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14359 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14359
