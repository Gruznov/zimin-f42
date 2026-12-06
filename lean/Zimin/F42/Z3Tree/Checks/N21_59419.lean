import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59419`: IDs 59419 … 59546

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59419 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59419
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59419, by decide⟩,⟨59420, by decide⟩,⟨59421, by decide⟩,⟨59422, by decide⟩,⟨59423, by decide⟩,⟨59424, by decide⟩,⟨59425, by decide⟩,⟨59426, by decide⟩,⟨59427, by decide⟩,⟨59428, by decide⟩,⟨59429, by decide⟩,⟨59430, by decide⟩,⟨59431, by decide⟩,⟨59432, by decide⟩,⟨59433, by decide⟩,⟨59434, by decide⟩]
def part1 : List (Fin 77381) := [⟨59435, by decide⟩,⟨59436, by decide⟩,⟨59437, by decide⟩,⟨59438, by decide⟩,⟨59439, by decide⟩,⟨59440, by decide⟩,⟨59441, by decide⟩,⟨59442, by decide⟩,⟨59443, by decide⟩,⟨59444, by decide⟩,⟨59445, by decide⟩,⟨59446, by decide⟩,⟨59447, by decide⟩,⟨59448, by decide⟩,⟨59449, by decide⟩,⟨59450, by decide⟩]
def part2 : List (Fin 77381) := [⟨59451, by decide⟩,⟨59452, by decide⟩,⟨59453, by decide⟩,⟨59454, by decide⟩,⟨59455, by decide⟩,⟨59456, by decide⟩,⟨59457, by decide⟩,⟨59458, by decide⟩,⟨59459, by decide⟩,⟨59460, by decide⟩,⟨59461, by decide⟩,⟨59462, by decide⟩,⟨59463, by decide⟩,⟨59464, by decide⟩,⟨59465, by decide⟩,⟨59466, by decide⟩]
def part3 : List (Fin 77381) := [⟨59467, by decide⟩,⟨59468, by decide⟩,⟨59469, by decide⟩,⟨59470, by decide⟩,⟨59471, by decide⟩,⟨59472, by decide⟩,⟨59473, by decide⟩,⟨59474, by decide⟩,⟨59475, by decide⟩,⟨59476, by decide⟩,⟨59477, by decide⟩,⟨59478, by decide⟩,⟨59479, by decide⟩,⟨59480, by decide⟩,⟨59481, by decide⟩,⟨59482, by decide⟩]
def part4 : List (Fin 77381) := [⟨59483, by decide⟩,⟨59484, by decide⟩,⟨59485, by decide⟩,⟨59486, by decide⟩,⟨59487, by decide⟩,⟨59488, by decide⟩,⟨59489, by decide⟩,⟨59490, by decide⟩,⟨59491, by decide⟩,⟨59492, by decide⟩,⟨59493, by decide⟩,⟨59494, by decide⟩,⟨59495, by decide⟩,⟨59496, by decide⟩,⟨59497, by decide⟩,⟨59498, by decide⟩]
def part5 : List (Fin 77381) := [⟨59499, by decide⟩,⟨59500, by decide⟩,⟨59501, by decide⟩,⟨59502, by decide⟩,⟨59503, by decide⟩,⟨59504, by decide⟩,⟨59505, by decide⟩,⟨59506, by decide⟩,⟨59507, by decide⟩,⟨59508, by decide⟩,⟨59509, by decide⟩,⟨59510, by decide⟩,⟨59511, by decide⟩,⟨59512, by decide⟩,⟨59513, by decide⟩,⟨59514, by decide⟩]
def part6 : List (Fin 77381) := [⟨59515, by decide⟩,⟨59516, by decide⟩,⟨59517, by decide⟩,⟨59518, by decide⟩,⟨59519, by decide⟩,⟨59520, by decide⟩,⟨59521, by decide⟩,⟨59522, by decide⟩,⟨59523, by decide⟩,⟨59524, by decide⟩,⟨59525, by decide⟩,⟨59526, by decide⟩,⟨59527, by decide⟩,⟨59528, by decide⟩,⟨59529, by decide⟩,⟨59530, by decide⟩]
def part7 : List (Fin 77381) := [⟨59531, by decide⟩,⟨59532, by decide⟩,⟨59533, by decide⟩,⟨59534, by decide⟩,⟨59535, by decide⟩,⟨59536, by decide⟩,⟨59537, by decide⟩,⟨59538, by decide⟩,⟨59539, by decide⟩,⟨59540, by decide⟩,⟨59541, by decide⟩,⟨59542, by decide⟩,⟨59543, by decide⟩,⟨59544, by decide⟩,⟨59545, by decide⟩,⟨59546, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59419 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59419 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59419
