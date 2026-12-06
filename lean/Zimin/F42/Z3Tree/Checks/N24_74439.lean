import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74439`: IDs 74439 … 74566

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74439 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74439
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74439, by decide⟩,⟨74440, by decide⟩,⟨74441, by decide⟩,⟨74442, by decide⟩,⟨74443, by decide⟩,⟨74444, by decide⟩,⟨74445, by decide⟩,⟨74446, by decide⟩,⟨74447, by decide⟩,⟨74448, by decide⟩,⟨74449, by decide⟩,⟨74450, by decide⟩,⟨74451, by decide⟩,⟨74452, by decide⟩,⟨74453, by decide⟩,⟨74454, by decide⟩]
def part1 : List (Fin 77381) := [⟨74455, by decide⟩,⟨74456, by decide⟩,⟨74457, by decide⟩,⟨74458, by decide⟩,⟨74459, by decide⟩,⟨74460, by decide⟩,⟨74461, by decide⟩,⟨74462, by decide⟩,⟨74463, by decide⟩,⟨74464, by decide⟩,⟨74465, by decide⟩,⟨74466, by decide⟩,⟨74467, by decide⟩,⟨74468, by decide⟩,⟨74469, by decide⟩,⟨74470, by decide⟩]
def part2 : List (Fin 77381) := [⟨74471, by decide⟩,⟨74472, by decide⟩,⟨74473, by decide⟩,⟨74474, by decide⟩,⟨74475, by decide⟩,⟨74476, by decide⟩,⟨74477, by decide⟩,⟨74478, by decide⟩,⟨74479, by decide⟩,⟨74480, by decide⟩,⟨74481, by decide⟩,⟨74482, by decide⟩,⟨74483, by decide⟩,⟨74484, by decide⟩,⟨74485, by decide⟩,⟨74486, by decide⟩]
def part3 : List (Fin 77381) := [⟨74487, by decide⟩,⟨74488, by decide⟩,⟨74489, by decide⟩,⟨74490, by decide⟩,⟨74491, by decide⟩,⟨74492, by decide⟩,⟨74493, by decide⟩,⟨74494, by decide⟩,⟨74495, by decide⟩,⟨74496, by decide⟩,⟨74497, by decide⟩,⟨74498, by decide⟩,⟨74499, by decide⟩,⟨74500, by decide⟩,⟨74501, by decide⟩,⟨74502, by decide⟩]
def part4 : List (Fin 77381) := [⟨74503, by decide⟩,⟨74504, by decide⟩,⟨74505, by decide⟩,⟨74506, by decide⟩,⟨74507, by decide⟩,⟨74508, by decide⟩,⟨74509, by decide⟩,⟨74510, by decide⟩,⟨74511, by decide⟩,⟨74512, by decide⟩,⟨74513, by decide⟩,⟨74514, by decide⟩,⟨74515, by decide⟩,⟨74516, by decide⟩,⟨74517, by decide⟩,⟨74518, by decide⟩]
def part5 : List (Fin 77381) := [⟨74519, by decide⟩,⟨74520, by decide⟩,⟨74521, by decide⟩,⟨74522, by decide⟩,⟨74523, by decide⟩,⟨74524, by decide⟩,⟨74525, by decide⟩,⟨74526, by decide⟩,⟨74527, by decide⟩,⟨74528, by decide⟩,⟨74529, by decide⟩,⟨74530, by decide⟩,⟨74531, by decide⟩,⟨74532, by decide⟩,⟨74533, by decide⟩,⟨74534, by decide⟩]
def part6 : List (Fin 77381) := [⟨74535, by decide⟩,⟨74536, by decide⟩,⟨74537, by decide⟩,⟨74538, by decide⟩,⟨74539, by decide⟩,⟨74540, by decide⟩,⟨74541, by decide⟩,⟨74542, by decide⟩,⟨74543, by decide⟩,⟨74544, by decide⟩,⟨74545, by decide⟩,⟨74546, by decide⟩,⟨74547, by decide⟩,⟨74548, by decide⟩,⟨74549, by decide⟩,⟨74550, by decide⟩]
def part7 : List (Fin 77381) := [⟨74551, by decide⟩,⟨74552, by decide⟩,⟨74553, by decide⟩,⟨74554, by decide⟩,⟨74555, by decide⟩,⟨74556, by decide⟩,⟨74557, by decide⟩,⟨74558, by decide⟩,⟨74559, by decide⟩,⟨74560, by decide⟩,⟨74561, by decide⟩,⟨74562, by decide⟩,⟨74563, by decide⟩,⟨74564, by decide⟩,⟨74565, by decide⟩,⟨74566, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74439 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74439 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74439
