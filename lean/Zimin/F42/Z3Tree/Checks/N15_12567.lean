import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12567`: IDs 12567 … 12694

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12567 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12567
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12567, by decide⟩,⟨12568, by decide⟩,⟨12569, by decide⟩,⟨12570, by decide⟩,⟨12571, by decide⟩,⟨12572, by decide⟩,⟨12573, by decide⟩,⟨12574, by decide⟩,⟨12575, by decide⟩,⟨12576, by decide⟩,⟨12577, by decide⟩,⟨12578, by decide⟩,⟨12579, by decide⟩,⟨12580, by decide⟩,⟨12581, by decide⟩,⟨12582, by decide⟩]
def part1 : List (Fin 77381) := [⟨12583, by decide⟩,⟨12584, by decide⟩,⟨12585, by decide⟩,⟨12586, by decide⟩,⟨12587, by decide⟩,⟨12588, by decide⟩,⟨12589, by decide⟩,⟨12590, by decide⟩,⟨12591, by decide⟩,⟨12592, by decide⟩,⟨12593, by decide⟩,⟨12594, by decide⟩,⟨12595, by decide⟩,⟨12596, by decide⟩,⟨12597, by decide⟩,⟨12598, by decide⟩]
def part2 : List (Fin 77381) := [⟨12599, by decide⟩,⟨12600, by decide⟩,⟨12601, by decide⟩,⟨12602, by decide⟩,⟨12603, by decide⟩,⟨12604, by decide⟩,⟨12605, by decide⟩,⟨12606, by decide⟩,⟨12607, by decide⟩,⟨12608, by decide⟩,⟨12609, by decide⟩,⟨12610, by decide⟩,⟨12611, by decide⟩,⟨12612, by decide⟩,⟨12613, by decide⟩,⟨12614, by decide⟩]
def part3 : List (Fin 77381) := [⟨12615, by decide⟩,⟨12616, by decide⟩,⟨12617, by decide⟩,⟨12618, by decide⟩,⟨12619, by decide⟩,⟨12620, by decide⟩,⟨12621, by decide⟩,⟨12622, by decide⟩,⟨12623, by decide⟩,⟨12624, by decide⟩,⟨12625, by decide⟩,⟨12626, by decide⟩,⟨12627, by decide⟩,⟨12628, by decide⟩,⟨12629, by decide⟩,⟨12630, by decide⟩]
def part4 : List (Fin 77381) := [⟨12631, by decide⟩,⟨12632, by decide⟩,⟨12633, by decide⟩,⟨12634, by decide⟩,⟨12635, by decide⟩,⟨12636, by decide⟩,⟨12637, by decide⟩,⟨12638, by decide⟩,⟨12639, by decide⟩,⟨12640, by decide⟩,⟨12641, by decide⟩,⟨12642, by decide⟩,⟨12643, by decide⟩,⟨12644, by decide⟩,⟨12645, by decide⟩,⟨12646, by decide⟩]
def part5 : List (Fin 77381) := [⟨12647, by decide⟩,⟨12648, by decide⟩,⟨12649, by decide⟩,⟨12650, by decide⟩,⟨12651, by decide⟩,⟨12652, by decide⟩,⟨12653, by decide⟩,⟨12654, by decide⟩,⟨12655, by decide⟩,⟨12656, by decide⟩,⟨12657, by decide⟩,⟨12658, by decide⟩,⟨12659, by decide⟩,⟨12660, by decide⟩,⟨12661, by decide⟩,⟨12662, by decide⟩]
def part6 : List (Fin 77381) := [⟨12663, by decide⟩,⟨12664, by decide⟩,⟨12665, by decide⟩,⟨12666, by decide⟩,⟨12667, by decide⟩,⟨12668, by decide⟩,⟨12669, by decide⟩,⟨12670, by decide⟩,⟨12671, by decide⟩,⟨12672, by decide⟩,⟨12673, by decide⟩,⟨12674, by decide⟩,⟨12675, by decide⟩,⟨12676, by decide⟩,⟨12677, by decide⟩,⟨12678, by decide⟩]
def part7 : List (Fin 77381) := [⟨12679, by decide⟩,⟨12680, by decide⟩,⟨12681, by decide⟩,⟨12682, by decide⟩,⟨12683, by decide⟩,⟨12684, by decide⟩,⟨12685, by decide⟩,⟨12686, by decide⟩,⟨12687, by decide⟩,⟨12688, by decide⟩,⟨12689, by decide⟩,⟨12690, by decide⟩,⟨12691, by decide⟩,⟨12692, by decide⟩,⟨12693, by decide⟩,⟨12694, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12567 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12567 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12567
