import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19595`: IDs 19595 … 19722

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19595 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19595
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19595, by decide⟩,⟨19596, by decide⟩,⟨19597, by decide⟩,⟨19598, by decide⟩,⟨19599, by decide⟩,⟨19600, by decide⟩,⟨19601, by decide⟩,⟨19602, by decide⟩,⟨19603, by decide⟩,⟨19604, by decide⟩,⟨19605, by decide⟩,⟨19606, by decide⟩,⟨19607, by decide⟩,⟨19608, by decide⟩,⟨19609, by decide⟩,⟨19610, by decide⟩]
def part1 : List (Fin 77381) := [⟨19611, by decide⟩,⟨19612, by decide⟩,⟨19613, by decide⟩,⟨19614, by decide⟩,⟨19615, by decide⟩,⟨19616, by decide⟩,⟨19617, by decide⟩,⟨19618, by decide⟩,⟨19619, by decide⟩,⟨19620, by decide⟩,⟨19621, by decide⟩,⟨19622, by decide⟩,⟨19623, by decide⟩,⟨19624, by decide⟩,⟨19625, by decide⟩,⟨19626, by decide⟩]
def part2 : List (Fin 77381) := [⟨19627, by decide⟩,⟨19628, by decide⟩,⟨19629, by decide⟩,⟨19630, by decide⟩,⟨19631, by decide⟩,⟨19632, by decide⟩,⟨19633, by decide⟩,⟨19634, by decide⟩,⟨19635, by decide⟩,⟨19636, by decide⟩,⟨19637, by decide⟩,⟨19638, by decide⟩,⟨19639, by decide⟩,⟨19640, by decide⟩,⟨19641, by decide⟩,⟨19642, by decide⟩]
def part3 : List (Fin 77381) := [⟨19643, by decide⟩,⟨19644, by decide⟩,⟨19645, by decide⟩,⟨19646, by decide⟩,⟨19647, by decide⟩,⟨19648, by decide⟩,⟨19649, by decide⟩,⟨19650, by decide⟩,⟨19651, by decide⟩,⟨19652, by decide⟩,⟨19653, by decide⟩,⟨19654, by decide⟩,⟨19655, by decide⟩,⟨19656, by decide⟩,⟨19657, by decide⟩,⟨19658, by decide⟩]
def part4 : List (Fin 77381) := [⟨19659, by decide⟩,⟨19660, by decide⟩,⟨19661, by decide⟩,⟨19662, by decide⟩,⟨19663, by decide⟩,⟨19664, by decide⟩,⟨19665, by decide⟩,⟨19666, by decide⟩,⟨19667, by decide⟩,⟨19668, by decide⟩,⟨19669, by decide⟩,⟨19670, by decide⟩,⟨19671, by decide⟩,⟨19672, by decide⟩,⟨19673, by decide⟩,⟨19674, by decide⟩]
def part5 : List (Fin 77381) := [⟨19675, by decide⟩,⟨19676, by decide⟩,⟨19677, by decide⟩,⟨19678, by decide⟩,⟨19679, by decide⟩,⟨19680, by decide⟩,⟨19681, by decide⟩,⟨19682, by decide⟩,⟨19683, by decide⟩,⟨19684, by decide⟩,⟨19685, by decide⟩,⟨19686, by decide⟩,⟨19687, by decide⟩,⟨19688, by decide⟩,⟨19689, by decide⟩,⟨19690, by decide⟩]
def part6 : List (Fin 77381) := [⟨19691, by decide⟩,⟨19692, by decide⟩,⟨19693, by decide⟩,⟨19694, by decide⟩,⟨19695, by decide⟩,⟨19696, by decide⟩,⟨19697, by decide⟩,⟨19698, by decide⟩,⟨19699, by decide⟩,⟨19700, by decide⟩,⟨19701, by decide⟩,⟨19702, by decide⟩,⟨19703, by decide⟩,⟨19704, by decide⟩,⟨19705, by decide⟩,⟨19706, by decide⟩]
def part7 : List (Fin 77381) := [⟨19707, by decide⟩,⟨19708, by decide⟩,⟨19709, by decide⟩,⟨19710, by decide⟩,⟨19711, by decide⟩,⟨19712, by decide⟩,⟨19713, by decide⟩,⟨19714, by decide⟩,⟨19715, by decide⟩,⟨19716, by decide⟩,⟨19717, by decide⟩,⟨19718, by decide⟩,⟨19719, by decide⟩,⟨19720, by decide⟩,⟨19721, by decide⟩,⟨19722, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19595 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19595 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19595
