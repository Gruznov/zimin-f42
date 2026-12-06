import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11543`: IDs 11543 … 11670

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11543 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11543
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11543, by decide⟩,⟨11544, by decide⟩,⟨11545, by decide⟩,⟨11546, by decide⟩,⟨11547, by decide⟩,⟨11548, by decide⟩,⟨11549, by decide⟩,⟨11550, by decide⟩,⟨11551, by decide⟩,⟨11552, by decide⟩,⟨11553, by decide⟩,⟨11554, by decide⟩,⟨11555, by decide⟩,⟨11556, by decide⟩,⟨11557, by decide⟩,⟨11558, by decide⟩]
def part1 : List (Fin 77381) := [⟨11559, by decide⟩,⟨11560, by decide⟩,⟨11561, by decide⟩,⟨11562, by decide⟩,⟨11563, by decide⟩,⟨11564, by decide⟩,⟨11565, by decide⟩,⟨11566, by decide⟩,⟨11567, by decide⟩,⟨11568, by decide⟩,⟨11569, by decide⟩,⟨11570, by decide⟩,⟨11571, by decide⟩,⟨11572, by decide⟩,⟨11573, by decide⟩,⟨11574, by decide⟩]
def part2 : List (Fin 77381) := [⟨11575, by decide⟩,⟨11576, by decide⟩,⟨11577, by decide⟩,⟨11578, by decide⟩,⟨11579, by decide⟩,⟨11580, by decide⟩,⟨11581, by decide⟩,⟨11582, by decide⟩,⟨11583, by decide⟩,⟨11584, by decide⟩,⟨11585, by decide⟩,⟨11586, by decide⟩,⟨11587, by decide⟩,⟨11588, by decide⟩,⟨11589, by decide⟩,⟨11590, by decide⟩]
def part3 : List (Fin 77381) := [⟨11591, by decide⟩,⟨11592, by decide⟩,⟨11593, by decide⟩,⟨11594, by decide⟩,⟨11595, by decide⟩,⟨11596, by decide⟩,⟨11597, by decide⟩,⟨11598, by decide⟩,⟨11599, by decide⟩,⟨11600, by decide⟩,⟨11601, by decide⟩,⟨11602, by decide⟩,⟨11603, by decide⟩,⟨11604, by decide⟩,⟨11605, by decide⟩,⟨11606, by decide⟩]
def part4 : List (Fin 77381) := [⟨11607, by decide⟩,⟨11608, by decide⟩,⟨11609, by decide⟩,⟨11610, by decide⟩,⟨11611, by decide⟩,⟨11612, by decide⟩,⟨11613, by decide⟩,⟨11614, by decide⟩,⟨11615, by decide⟩,⟨11616, by decide⟩,⟨11617, by decide⟩,⟨11618, by decide⟩,⟨11619, by decide⟩,⟨11620, by decide⟩,⟨11621, by decide⟩,⟨11622, by decide⟩]
def part5 : List (Fin 77381) := [⟨11623, by decide⟩,⟨11624, by decide⟩,⟨11625, by decide⟩,⟨11626, by decide⟩,⟨11627, by decide⟩,⟨11628, by decide⟩,⟨11629, by decide⟩,⟨11630, by decide⟩,⟨11631, by decide⟩,⟨11632, by decide⟩,⟨11633, by decide⟩,⟨11634, by decide⟩,⟨11635, by decide⟩,⟨11636, by decide⟩,⟨11637, by decide⟩,⟨11638, by decide⟩]
def part6 : List (Fin 77381) := [⟨11639, by decide⟩,⟨11640, by decide⟩,⟨11641, by decide⟩,⟨11642, by decide⟩,⟨11643, by decide⟩,⟨11644, by decide⟩,⟨11645, by decide⟩,⟨11646, by decide⟩,⟨11647, by decide⟩,⟨11648, by decide⟩,⟨11649, by decide⟩,⟨11650, by decide⟩,⟨11651, by decide⟩,⟨11652, by decide⟩,⟨11653, by decide⟩,⟨11654, by decide⟩]
def part7 : List (Fin 77381) := [⟨11655, by decide⟩,⟨11656, by decide⟩,⟨11657, by decide⟩,⟨11658, by decide⟩,⟨11659, by decide⟩,⟨11660, by decide⟩,⟨11661, by decide⟩,⟨11662, by decide⟩,⟨11663, by decide⟩,⟨11664, by decide⟩,⟨11665, by decide⟩,⟨11666, by decide⟩,⟨11667, by decide⟩,⟨11668, by decide⟩,⟨11669, by decide⟩,⟨11670, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11543 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11543 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11543
