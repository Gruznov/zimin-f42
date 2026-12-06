import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_54483`: IDs 54483 … 54610

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54483 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_54483
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54483, by decide⟩,⟨54484, by decide⟩,⟨54485, by decide⟩,⟨54486, by decide⟩,⟨54487, by decide⟩,⟨54488, by decide⟩,⟨54489, by decide⟩,⟨54490, by decide⟩,⟨54491, by decide⟩,⟨54492, by decide⟩,⟨54493, by decide⟩,⟨54494, by decide⟩,⟨54495, by decide⟩,⟨54496, by decide⟩,⟨54497, by decide⟩,⟨54498, by decide⟩]
def part1 : List (Fin 77381) := [⟨54499, by decide⟩,⟨54500, by decide⟩,⟨54501, by decide⟩,⟨54502, by decide⟩,⟨54503, by decide⟩,⟨54504, by decide⟩,⟨54505, by decide⟩,⟨54506, by decide⟩,⟨54507, by decide⟩,⟨54508, by decide⟩,⟨54509, by decide⟩,⟨54510, by decide⟩,⟨54511, by decide⟩,⟨54512, by decide⟩,⟨54513, by decide⟩,⟨54514, by decide⟩]
def part2 : List (Fin 77381) := [⟨54515, by decide⟩,⟨54516, by decide⟩,⟨54517, by decide⟩,⟨54518, by decide⟩,⟨54519, by decide⟩,⟨54520, by decide⟩,⟨54521, by decide⟩,⟨54522, by decide⟩,⟨54523, by decide⟩,⟨54524, by decide⟩,⟨54525, by decide⟩,⟨54526, by decide⟩,⟨54527, by decide⟩,⟨54528, by decide⟩,⟨54529, by decide⟩,⟨54530, by decide⟩]
def part3 : List (Fin 77381) := [⟨54531, by decide⟩,⟨54532, by decide⟩,⟨54533, by decide⟩,⟨54534, by decide⟩,⟨54535, by decide⟩,⟨54536, by decide⟩,⟨54537, by decide⟩,⟨54538, by decide⟩,⟨54539, by decide⟩,⟨54540, by decide⟩,⟨54541, by decide⟩,⟨54542, by decide⟩,⟨54543, by decide⟩,⟨54544, by decide⟩,⟨54545, by decide⟩,⟨54546, by decide⟩]
def part4 : List (Fin 77381) := [⟨54547, by decide⟩,⟨54548, by decide⟩,⟨54549, by decide⟩,⟨54550, by decide⟩,⟨54551, by decide⟩,⟨54552, by decide⟩,⟨54553, by decide⟩,⟨54554, by decide⟩,⟨54555, by decide⟩,⟨54556, by decide⟩,⟨54557, by decide⟩,⟨54558, by decide⟩,⟨54559, by decide⟩,⟨54560, by decide⟩,⟨54561, by decide⟩,⟨54562, by decide⟩]
def part5 : List (Fin 77381) := [⟨54563, by decide⟩,⟨54564, by decide⟩,⟨54565, by decide⟩,⟨54566, by decide⟩,⟨54567, by decide⟩,⟨54568, by decide⟩,⟨54569, by decide⟩,⟨54570, by decide⟩,⟨54571, by decide⟩,⟨54572, by decide⟩,⟨54573, by decide⟩,⟨54574, by decide⟩,⟨54575, by decide⟩,⟨54576, by decide⟩,⟨54577, by decide⟩,⟨54578, by decide⟩]
def part6 : List (Fin 77381) := [⟨54579, by decide⟩,⟨54580, by decide⟩,⟨54581, by decide⟩,⟨54582, by decide⟩,⟨54583, by decide⟩,⟨54584, by decide⟩,⟨54585, by decide⟩,⟨54586, by decide⟩,⟨54587, by decide⟩,⟨54588, by decide⟩,⟨54589, by decide⟩,⟨54590, by decide⟩,⟨54591, by decide⟩,⟨54592, by decide⟩,⟨54593, by decide⟩,⟨54594, by decide⟩]
def part7 : List (Fin 77381) := [⟨54595, by decide⟩,⟨54596, by decide⟩,⟨54597, by decide⟩,⟨54598, by decide⟩,⟨54599, by decide⟩,⟨54600, by decide⟩,⟨54601, by decide⟩,⟨54602, by decide⟩,⟨54603, by decide⟩,⟨54604, by decide⟩,⟨54605, by decide⟩,⟨54606, by decide⟩,⟨54607, by decide⟩,⟨54608, by decide⟩,⟨54609, by decide⟩,⟨54610, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54483 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54483 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_54483
