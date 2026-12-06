import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_06523`: IDs 6523 … 6650

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6523 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_06523
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6523, by decide⟩,⟨6524, by decide⟩,⟨6525, by decide⟩,⟨6526, by decide⟩,⟨6527, by decide⟩,⟨6528, by decide⟩,⟨6529, by decide⟩,⟨6530, by decide⟩,⟨6531, by decide⟩,⟨6532, by decide⟩,⟨6533, by decide⟩,⟨6534, by decide⟩,⟨6535, by decide⟩,⟨6536, by decide⟩,⟨6537, by decide⟩,⟨6538, by decide⟩]
def part1 : List (Fin 77381) := [⟨6539, by decide⟩,⟨6540, by decide⟩,⟨6541, by decide⟩,⟨6542, by decide⟩,⟨6543, by decide⟩,⟨6544, by decide⟩,⟨6545, by decide⟩,⟨6546, by decide⟩,⟨6547, by decide⟩,⟨6548, by decide⟩,⟨6549, by decide⟩,⟨6550, by decide⟩,⟨6551, by decide⟩,⟨6552, by decide⟩,⟨6553, by decide⟩,⟨6554, by decide⟩]
def part2 : List (Fin 77381) := [⟨6555, by decide⟩,⟨6556, by decide⟩,⟨6557, by decide⟩,⟨6558, by decide⟩,⟨6559, by decide⟩,⟨6560, by decide⟩,⟨6561, by decide⟩,⟨6562, by decide⟩,⟨6563, by decide⟩,⟨6564, by decide⟩,⟨6565, by decide⟩,⟨6566, by decide⟩,⟨6567, by decide⟩,⟨6568, by decide⟩,⟨6569, by decide⟩,⟨6570, by decide⟩]
def part3 : List (Fin 77381) := [⟨6571, by decide⟩,⟨6572, by decide⟩,⟨6573, by decide⟩,⟨6574, by decide⟩,⟨6575, by decide⟩,⟨6576, by decide⟩,⟨6577, by decide⟩,⟨6578, by decide⟩,⟨6579, by decide⟩,⟨6580, by decide⟩,⟨6581, by decide⟩,⟨6582, by decide⟩,⟨6583, by decide⟩,⟨6584, by decide⟩,⟨6585, by decide⟩,⟨6586, by decide⟩]
def part4 : List (Fin 77381) := [⟨6587, by decide⟩,⟨6588, by decide⟩,⟨6589, by decide⟩,⟨6590, by decide⟩,⟨6591, by decide⟩,⟨6592, by decide⟩,⟨6593, by decide⟩,⟨6594, by decide⟩,⟨6595, by decide⟩,⟨6596, by decide⟩,⟨6597, by decide⟩,⟨6598, by decide⟩,⟨6599, by decide⟩,⟨6600, by decide⟩,⟨6601, by decide⟩,⟨6602, by decide⟩]
def part5 : List (Fin 77381) := [⟨6603, by decide⟩,⟨6604, by decide⟩,⟨6605, by decide⟩,⟨6606, by decide⟩,⟨6607, by decide⟩,⟨6608, by decide⟩,⟨6609, by decide⟩,⟨6610, by decide⟩,⟨6611, by decide⟩,⟨6612, by decide⟩,⟨6613, by decide⟩,⟨6614, by decide⟩,⟨6615, by decide⟩,⟨6616, by decide⟩,⟨6617, by decide⟩,⟨6618, by decide⟩]
def part6 : List (Fin 77381) := [⟨6619, by decide⟩,⟨6620, by decide⟩,⟨6621, by decide⟩,⟨6622, by decide⟩,⟨6623, by decide⟩,⟨6624, by decide⟩,⟨6625, by decide⟩,⟨6626, by decide⟩,⟨6627, by decide⟩,⟨6628, by decide⟩,⟨6629, by decide⟩,⟨6630, by decide⟩,⟨6631, by decide⟩,⟨6632, by decide⟩,⟨6633, by decide⟩,⟨6634, by decide⟩]
def part7 : List (Fin 77381) := [⟨6635, by decide⟩,⟨6636, by decide⟩,⟨6637, by decide⟩,⟨6638, by decide⟩,⟨6639, by decide⟩,⟨6640, by decide⟩,⟨6641, by decide⟩,⟨6642, by decide⟩,⟨6643, by decide⟩,⟨6644, by decide⟩,⟨6645, by decide⟩,⟨6646, by decide⟩,⟨6647, by decide⟩,⟨6648, by decide⟩,⟨6649, by decide⟩,⟨6650, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6523 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6523 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_06523
