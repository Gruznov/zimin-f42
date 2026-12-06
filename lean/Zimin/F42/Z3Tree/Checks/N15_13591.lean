import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13591`: IDs 13591 … 13718

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13591 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13591
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13591, by decide⟩,⟨13592, by decide⟩,⟨13593, by decide⟩,⟨13594, by decide⟩,⟨13595, by decide⟩,⟨13596, by decide⟩,⟨13597, by decide⟩,⟨13598, by decide⟩,⟨13599, by decide⟩,⟨13600, by decide⟩,⟨13601, by decide⟩,⟨13602, by decide⟩,⟨13603, by decide⟩,⟨13604, by decide⟩,⟨13605, by decide⟩,⟨13606, by decide⟩]
def part1 : List (Fin 77381) := [⟨13607, by decide⟩,⟨13608, by decide⟩,⟨13609, by decide⟩,⟨13610, by decide⟩,⟨13611, by decide⟩,⟨13612, by decide⟩,⟨13613, by decide⟩,⟨13614, by decide⟩,⟨13615, by decide⟩,⟨13616, by decide⟩,⟨13617, by decide⟩,⟨13618, by decide⟩,⟨13619, by decide⟩,⟨13620, by decide⟩,⟨13621, by decide⟩,⟨13622, by decide⟩]
def part2 : List (Fin 77381) := [⟨13623, by decide⟩,⟨13624, by decide⟩,⟨13625, by decide⟩,⟨13626, by decide⟩,⟨13627, by decide⟩,⟨13628, by decide⟩,⟨13629, by decide⟩,⟨13630, by decide⟩,⟨13631, by decide⟩,⟨13632, by decide⟩,⟨13633, by decide⟩,⟨13634, by decide⟩,⟨13635, by decide⟩,⟨13636, by decide⟩,⟨13637, by decide⟩,⟨13638, by decide⟩]
def part3 : List (Fin 77381) := [⟨13639, by decide⟩,⟨13640, by decide⟩,⟨13641, by decide⟩,⟨13642, by decide⟩,⟨13643, by decide⟩,⟨13644, by decide⟩,⟨13645, by decide⟩,⟨13646, by decide⟩,⟨13647, by decide⟩,⟨13648, by decide⟩,⟨13649, by decide⟩,⟨13650, by decide⟩,⟨13651, by decide⟩,⟨13652, by decide⟩,⟨13653, by decide⟩,⟨13654, by decide⟩]
def part4 : List (Fin 77381) := [⟨13655, by decide⟩,⟨13656, by decide⟩,⟨13657, by decide⟩,⟨13658, by decide⟩,⟨13659, by decide⟩,⟨13660, by decide⟩,⟨13661, by decide⟩,⟨13662, by decide⟩,⟨13663, by decide⟩,⟨13664, by decide⟩,⟨13665, by decide⟩,⟨13666, by decide⟩,⟨13667, by decide⟩,⟨13668, by decide⟩,⟨13669, by decide⟩,⟨13670, by decide⟩]
def part5 : List (Fin 77381) := [⟨13671, by decide⟩,⟨13672, by decide⟩,⟨13673, by decide⟩,⟨13674, by decide⟩,⟨13675, by decide⟩,⟨13676, by decide⟩,⟨13677, by decide⟩,⟨13678, by decide⟩,⟨13679, by decide⟩,⟨13680, by decide⟩,⟨13681, by decide⟩,⟨13682, by decide⟩,⟨13683, by decide⟩,⟨13684, by decide⟩,⟨13685, by decide⟩,⟨13686, by decide⟩]
def part6 : List (Fin 77381) := [⟨13687, by decide⟩,⟨13688, by decide⟩,⟨13689, by decide⟩,⟨13690, by decide⟩,⟨13691, by decide⟩,⟨13692, by decide⟩,⟨13693, by decide⟩,⟨13694, by decide⟩,⟨13695, by decide⟩,⟨13696, by decide⟩,⟨13697, by decide⟩,⟨13698, by decide⟩,⟨13699, by decide⟩,⟨13700, by decide⟩,⟨13701, by decide⟩,⟨13702, by decide⟩]
def part7 : List (Fin 77381) := [⟨13703, by decide⟩,⟨13704, by decide⟩,⟨13705, by decide⟩,⟨13706, by decide⟩,⟨13707, by decide⟩,⟨13708, by decide⟩,⟨13709, by decide⟩,⟨13710, by decide⟩,⟨13711, by decide⟩,⟨13712, by decide⟩,⟨13713, by decide⟩,⟨13714, by decide⟩,⟨13715, by decide⟩,⟨13716, by decide⟩,⟨13717, by decide⟩,⟨13718, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13591 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13591 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13591
