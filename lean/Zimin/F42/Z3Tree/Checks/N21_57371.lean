import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57371`: IDs 57371 … 57498

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57371 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57371
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57371, by decide⟩,⟨57372, by decide⟩,⟨57373, by decide⟩,⟨57374, by decide⟩,⟨57375, by decide⟩,⟨57376, by decide⟩,⟨57377, by decide⟩,⟨57378, by decide⟩,⟨57379, by decide⟩,⟨57380, by decide⟩,⟨57381, by decide⟩,⟨57382, by decide⟩,⟨57383, by decide⟩,⟨57384, by decide⟩,⟨57385, by decide⟩,⟨57386, by decide⟩]
def part1 : List (Fin 77381) := [⟨57387, by decide⟩,⟨57388, by decide⟩,⟨57389, by decide⟩,⟨57390, by decide⟩,⟨57391, by decide⟩,⟨57392, by decide⟩,⟨57393, by decide⟩,⟨57394, by decide⟩,⟨57395, by decide⟩,⟨57396, by decide⟩,⟨57397, by decide⟩,⟨57398, by decide⟩,⟨57399, by decide⟩,⟨57400, by decide⟩,⟨57401, by decide⟩,⟨57402, by decide⟩]
def part2 : List (Fin 77381) := [⟨57403, by decide⟩,⟨57404, by decide⟩,⟨57405, by decide⟩,⟨57406, by decide⟩,⟨57407, by decide⟩,⟨57408, by decide⟩,⟨57409, by decide⟩,⟨57410, by decide⟩,⟨57411, by decide⟩,⟨57412, by decide⟩,⟨57413, by decide⟩,⟨57414, by decide⟩,⟨57415, by decide⟩,⟨57416, by decide⟩,⟨57417, by decide⟩,⟨57418, by decide⟩]
def part3 : List (Fin 77381) := [⟨57419, by decide⟩,⟨57420, by decide⟩,⟨57421, by decide⟩,⟨57422, by decide⟩,⟨57423, by decide⟩,⟨57424, by decide⟩,⟨57425, by decide⟩,⟨57426, by decide⟩,⟨57427, by decide⟩,⟨57428, by decide⟩,⟨57429, by decide⟩,⟨57430, by decide⟩,⟨57431, by decide⟩,⟨57432, by decide⟩,⟨57433, by decide⟩,⟨57434, by decide⟩]
def part4 : List (Fin 77381) := [⟨57435, by decide⟩,⟨57436, by decide⟩,⟨57437, by decide⟩,⟨57438, by decide⟩,⟨57439, by decide⟩,⟨57440, by decide⟩,⟨57441, by decide⟩,⟨57442, by decide⟩,⟨57443, by decide⟩,⟨57444, by decide⟩,⟨57445, by decide⟩,⟨57446, by decide⟩,⟨57447, by decide⟩,⟨57448, by decide⟩,⟨57449, by decide⟩,⟨57450, by decide⟩]
def part5 : List (Fin 77381) := [⟨57451, by decide⟩,⟨57452, by decide⟩,⟨57453, by decide⟩,⟨57454, by decide⟩,⟨57455, by decide⟩,⟨57456, by decide⟩,⟨57457, by decide⟩,⟨57458, by decide⟩,⟨57459, by decide⟩,⟨57460, by decide⟩,⟨57461, by decide⟩,⟨57462, by decide⟩,⟨57463, by decide⟩,⟨57464, by decide⟩,⟨57465, by decide⟩,⟨57466, by decide⟩]
def part6 : List (Fin 77381) := [⟨57467, by decide⟩,⟨57468, by decide⟩,⟨57469, by decide⟩,⟨57470, by decide⟩,⟨57471, by decide⟩,⟨57472, by decide⟩,⟨57473, by decide⟩,⟨57474, by decide⟩,⟨57475, by decide⟩,⟨57476, by decide⟩,⟨57477, by decide⟩,⟨57478, by decide⟩,⟨57479, by decide⟩,⟨57480, by decide⟩,⟨57481, by decide⟩,⟨57482, by decide⟩]
def part7 : List (Fin 77381) := [⟨57483, by decide⟩,⟨57484, by decide⟩,⟨57485, by decide⟩,⟨57486, by decide⟩,⟨57487, by decide⟩,⟨57488, by decide⟩,⟨57489, by decide⟩,⟨57490, by decide⟩,⟨57491, by decide⟩,⟨57492, by decide⟩,⟨57493, by decide⟩,⟨57494, by decide⟩,⟨57495, by decide⟩,⟨57496, by decide⟩,⟨57497, by decide⟩,⟨57498, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57371 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57371 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57371
