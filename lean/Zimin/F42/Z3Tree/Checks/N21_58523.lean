import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58523`: IDs 58523 … 58650

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58523 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58523
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58523, by decide⟩,⟨58524, by decide⟩,⟨58525, by decide⟩,⟨58526, by decide⟩,⟨58527, by decide⟩,⟨58528, by decide⟩,⟨58529, by decide⟩,⟨58530, by decide⟩,⟨58531, by decide⟩,⟨58532, by decide⟩,⟨58533, by decide⟩,⟨58534, by decide⟩,⟨58535, by decide⟩,⟨58536, by decide⟩,⟨58537, by decide⟩,⟨58538, by decide⟩]
def part1 : List (Fin 77381) := [⟨58539, by decide⟩,⟨58540, by decide⟩,⟨58541, by decide⟩,⟨58542, by decide⟩,⟨58543, by decide⟩,⟨58544, by decide⟩,⟨58545, by decide⟩,⟨58546, by decide⟩,⟨58547, by decide⟩,⟨58548, by decide⟩,⟨58549, by decide⟩,⟨58550, by decide⟩,⟨58551, by decide⟩,⟨58552, by decide⟩,⟨58553, by decide⟩,⟨58554, by decide⟩]
def part2 : List (Fin 77381) := [⟨58555, by decide⟩,⟨58556, by decide⟩,⟨58557, by decide⟩,⟨58558, by decide⟩,⟨58559, by decide⟩,⟨58560, by decide⟩,⟨58561, by decide⟩,⟨58562, by decide⟩,⟨58563, by decide⟩,⟨58564, by decide⟩,⟨58565, by decide⟩,⟨58566, by decide⟩,⟨58567, by decide⟩,⟨58568, by decide⟩,⟨58569, by decide⟩,⟨58570, by decide⟩]
def part3 : List (Fin 77381) := [⟨58571, by decide⟩,⟨58572, by decide⟩,⟨58573, by decide⟩,⟨58574, by decide⟩,⟨58575, by decide⟩,⟨58576, by decide⟩,⟨58577, by decide⟩,⟨58578, by decide⟩,⟨58579, by decide⟩,⟨58580, by decide⟩,⟨58581, by decide⟩,⟨58582, by decide⟩,⟨58583, by decide⟩,⟨58584, by decide⟩,⟨58585, by decide⟩,⟨58586, by decide⟩]
def part4 : List (Fin 77381) := [⟨58587, by decide⟩,⟨58588, by decide⟩,⟨58589, by decide⟩,⟨58590, by decide⟩,⟨58591, by decide⟩,⟨58592, by decide⟩,⟨58593, by decide⟩,⟨58594, by decide⟩,⟨58595, by decide⟩,⟨58596, by decide⟩,⟨58597, by decide⟩,⟨58598, by decide⟩,⟨58599, by decide⟩,⟨58600, by decide⟩,⟨58601, by decide⟩,⟨58602, by decide⟩]
def part5 : List (Fin 77381) := [⟨58603, by decide⟩,⟨58604, by decide⟩,⟨58605, by decide⟩,⟨58606, by decide⟩,⟨58607, by decide⟩,⟨58608, by decide⟩,⟨58609, by decide⟩,⟨58610, by decide⟩,⟨58611, by decide⟩,⟨58612, by decide⟩,⟨58613, by decide⟩,⟨58614, by decide⟩,⟨58615, by decide⟩,⟨58616, by decide⟩,⟨58617, by decide⟩,⟨58618, by decide⟩]
def part6 : List (Fin 77381) := [⟨58619, by decide⟩,⟨58620, by decide⟩,⟨58621, by decide⟩,⟨58622, by decide⟩,⟨58623, by decide⟩,⟨58624, by decide⟩,⟨58625, by decide⟩,⟨58626, by decide⟩,⟨58627, by decide⟩,⟨58628, by decide⟩,⟨58629, by decide⟩,⟨58630, by decide⟩,⟨58631, by decide⟩,⟨58632, by decide⟩,⟨58633, by decide⟩,⟨58634, by decide⟩]
def part7 : List (Fin 77381) := [⟨58635, by decide⟩,⟨58636, by decide⟩,⟨58637, by decide⟩,⟨58638, by decide⟩,⟨58639, by decide⟩,⟨58640, by decide⟩,⟨58641, by decide⟩,⟨58642, by decide⟩,⟨58643, by decide⟩,⟨58644, by decide⟩,⟨58645, by decide⟩,⟨58646, by decide⟩,⟨58647, by decide⟩,⟨58648, by decide⟩,⟨58649, by decide⟩,⟨58650, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58523 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58523 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58523
