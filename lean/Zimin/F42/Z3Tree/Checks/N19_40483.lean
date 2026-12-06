import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40483`: IDs 40483 … 40610

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40483 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40483
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40483, by decide⟩,⟨40484, by decide⟩,⟨40485, by decide⟩,⟨40486, by decide⟩,⟨40487, by decide⟩,⟨40488, by decide⟩,⟨40489, by decide⟩,⟨40490, by decide⟩,⟨40491, by decide⟩,⟨40492, by decide⟩,⟨40493, by decide⟩,⟨40494, by decide⟩,⟨40495, by decide⟩,⟨40496, by decide⟩,⟨40497, by decide⟩,⟨40498, by decide⟩]
def part1 : List (Fin 77381) := [⟨40499, by decide⟩,⟨40500, by decide⟩,⟨40501, by decide⟩,⟨40502, by decide⟩,⟨40503, by decide⟩,⟨40504, by decide⟩,⟨40505, by decide⟩,⟨40506, by decide⟩,⟨40507, by decide⟩,⟨40508, by decide⟩,⟨40509, by decide⟩,⟨40510, by decide⟩,⟨40511, by decide⟩,⟨40512, by decide⟩,⟨40513, by decide⟩,⟨40514, by decide⟩]
def part2 : List (Fin 77381) := [⟨40515, by decide⟩,⟨40516, by decide⟩,⟨40517, by decide⟩,⟨40518, by decide⟩,⟨40519, by decide⟩,⟨40520, by decide⟩,⟨40521, by decide⟩,⟨40522, by decide⟩,⟨40523, by decide⟩,⟨40524, by decide⟩,⟨40525, by decide⟩,⟨40526, by decide⟩,⟨40527, by decide⟩,⟨40528, by decide⟩,⟨40529, by decide⟩,⟨40530, by decide⟩]
def part3 : List (Fin 77381) := [⟨40531, by decide⟩,⟨40532, by decide⟩,⟨40533, by decide⟩,⟨40534, by decide⟩,⟨40535, by decide⟩,⟨40536, by decide⟩,⟨40537, by decide⟩,⟨40538, by decide⟩,⟨40539, by decide⟩,⟨40540, by decide⟩,⟨40541, by decide⟩,⟨40542, by decide⟩,⟨40543, by decide⟩,⟨40544, by decide⟩,⟨40545, by decide⟩,⟨40546, by decide⟩]
def part4 : List (Fin 77381) := [⟨40547, by decide⟩,⟨40548, by decide⟩,⟨40549, by decide⟩,⟨40550, by decide⟩,⟨40551, by decide⟩,⟨40552, by decide⟩,⟨40553, by decide⟩,⟨40554, by decide⟩,⟨40555, by decide⟩,⟨40556, by decide⟩,⟨40557, by decide⟩,⟨40558, by decide⟩,⟨40559, by decide⟩,⟨40560, by decide⟩,⟨40561, by decide⟩,⟨40562, by decide⟩]
def part5 : List (Fin 77381) := [⟨40563, by decide⟩,⟨40564, by decide⟩,⟨40565, by decide⟩,⟨40566, by decide⟩,⟨40567, by decide⟩,⟨40568, by decide⟩,⟨40569, by decide⟩,⟨40570, by decide⟩,⟨40571, by decide⟩,⟨40572, by decide⟩,⟨40573, by decide⟩,⟨40574, by decide⟩,⟨40575, by decide⟩,⟨40576, by decide⟩,⟨40577, by decide⟩,⟨40578, by decide⟩]
def part6 : List (Fin 77381) := [⟨40579, by decide⟩,⟨40580, by decide⟩,⟨40581, by decide⟩,⟨40582, by decide⟩,⟨40583, by decide⟩,⟨40584, by decide⟩,⟨40585, by decide⟩,⟨40586, by decide⟩,⟨40587, by decide⟩,⟨40588, by decide⟩,⟨40589, by decide⟩,⟨40590, by decide⟩,⟨40591, by decide⟩,⟨40592, by decide⟩,⟨40593, by decide⟩,⟨40594, by decide⟩]
def part7 : List (Fin 77381) := [⟨40595, by decide⟩,⟨40596, by decide⟩,⟨40597, by decide⟩,⟨40598, by decide⟩,⟨40599, by decide⟩,⟨40600, by decide⟩,⟨40601, by decide⟩,⟨40602, by decide⟩,⟨40603, by decide⟩,⟨40604, by decide⟩,⟨40605, by decide⟩,⟨40606, by decide⟩,⟨40607, by decide⟩,⟨40608, by decide⟩,⟨40609, by decide⟩,⟨40610, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40483 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40483 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40483
