import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41507`: IDs 41507 … 41634

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41507 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41507
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41507, by decide⟩,⟨41508, by decide⟩,⟨41509, by decide⟩,⟨41510, by decide⟩,⟨41511, by decide⟩,⟨41512, by decide⟩,⟨41513, by decide⟩,⟨41514, by decide⟩,⟨41515, by decide⟩,⟨41516, by decide⟩,⟨41517, by decide⟩,⟨41518, by decide⟩,⟨41519, by decide⟩,⟨41520, by decide⟩,⟨41521, by decide⟩,⟨41522, by decide⟩]
def part1 : List (Fin 77381) := [⟨41523, by decide⟩,⟨41524, by decide⟩,⟨41525, by decide⟩,⟨41526, by decide⟩,⟨41527, by decide⟩,⟨41528, by decide⟩,⟨41529, by decide⟩,⟨41530, by decide⟩,⟨41531, by decide⟩,⟨41532, by decide⟩,⟨41533, by decide⟩,⟨41534, by decide⟩,⟨41535, by decide⟩,⟨41536, by decide⟩,⟨41537, by decide⟩,⟨41538, by decide⟩]
def part2 : List (Fin 77381) := [⟨41539, by decide⟩,⟨41540, by decide⟩,⟨41541, by decide⟩,⟨41542, by decide⟩,⟨41543, by decide⟩,⟨41544, by decide⟩,⟨41545, by decide⟩,⟨41546, by decide⟩,⟨41547, by decide⟩,⟨41548, by decide⟩,⟨41549, by decide⟩,⟨41550, by decide⟩,⟨41551, by decide⟩,⟨41552, by decide⟩,⟨41553, by decide⟩,⟨41554, by decide⟩]
def part3 : List (Fin 77381) := [⟨41555, by decide⟩,⟨41556, by decide⟩,⟨41557, by decide⟩,⟨41558, by decide⟩,⟨41559, by decide⟩,⟨41560, by decide⟩,⟨41561, by decide⟩,⟨41562, by decide⟩,⟨41563, by decide⟩,⟨41564, by decide⟩,⟨41565, by decide⟩,⟨41566, by decide⟩,⟨41567, by decide⟩,⟨41568, by decide⟩,⟨41569, by decide⟩,⟨41570, by decide⟩]
def part4 : List (Fin 77381) := [⟨41571, by decide⟩,⟨41572, by decide⟩,⟨41573, by decide⟩,⟨41574, by decide⟩,⟨41575, by decide⟩,⟨41576, by decide⟩,⟨41577, by decide⟩,⟨41578, by decide⟩,⟨41579, by decide⟩,⟨41580, by decide⟩,⟨41581, by decide⟩,⟨41582, by decide⟩,⟨41583, by decide⟩,⟨41584, by decide⟩,⟨41585, by decide⟩,⟨41586, by decide⟩]
def part5 : List (Fin 77381) := [⟨41587, by decide⟩,⟨41588, by decide⟩,⟨41589, by decide⟩,⟨41590, by decide⟩,⟨41591, by decide⟩,⟨41592, by decide⟩,⟨41593, by decide⟩,⟨41594, by decide⟩,⟨41595, by decide⟩,⟨41596, by decide⟩,⟨41597, by decide⟩,⟨41598, by decide⟩,⟨41599, by decide⟩,⟨41600, by decide⟩,⟨41601, by decide⟩,⟨41602, by decide⟩]
def part6 : List (Fin 77381) := [⟨41603, by decide⟩,⟨41604, by decide⟩,⟨41605, by decide⟩,⟨41606, by decide⟩,⟨41607, by decide⟩,⟨41608, by decide⟩,⟨41609, by decide⟩,⟨41610, by decide⟩,⟨41611, by decide⟩,⟨41612, by decide⟩,⟨41613, by decide⟩,⟨41614, by decide⟩,⟨41615, by decide⟩,⟨41616, by decide⟩,⟨41617, by decide⟩,⟨41618, by decide⟩]
def part7 : List (Fin 77381) := [⟨41619, by decide⟩,⟨41620, by decide⟩,⟨41621, by decide⟩,⟨41622, by decide⟩,⟨41623, by decide⟩,⟨41624, by decide⟩,⟨41625, by decide⟩,⟨41626, by decide⟩,⟨41627, by decide⟩,⟨41628, by decide⟩,⟨41629, by decide⟩,⟨41630, by decide⟩,⟨41631, by decide⟩,⟨41632, by decide⟩,⟨41633, by decide⟩,⟨41634, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41507 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41507 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41507
