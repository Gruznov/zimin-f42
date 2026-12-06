import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22633`: IDs 22633 … 22760

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22633 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22633
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22633, by decide⟩,⟨22634, by decide⟩,⟨22635, by decide⟩,⟨22636, by decide⟩,⟨22637, by decide⟩,⟨22638, by decide⟩,⟨22639, by decide⟩,⟨22640, by decide⟩,⟨22641, by decide⟩,⟨22642, by decide⟩,⟨22643, by decide⟩,⟨22644, by decide⟩,⟨22645, by decide⟩,⟨22646, by decide⟩,⟨22647, by decide⟩,⟨22648, by decide⟩]
def part1 : List (Fin 77381) := [⟨22649, by decide⟩,⟨22650, by decide⟩,⟨22651, by decide⟩,⟨22652, by decide⟩,⟨22653, by decide⟩,⟨22654, by decide⟩,⟨22655, by decide⟩,⟨22656, by decide⟩,⟨22657, by decide⟩,⟨22658, by decide⟩,⟨22659, by decide⟩,⟨22660, by decide⟩,⟨22661, by decide⟩,⟨22662, by decide⟩,⟨22663, by decide⟩,⟨22664, by decide⟩]
def part2 : List (Fin 77381) := [⟨22665, by decide⟩,⟨22666, by decide⟩,⟨22667, by decide⟩,⟨22668, by decide⟩,⟨22669, by decide⟩,⟨22670, by decide⟩,⟨22671, by decide⟩,⟨22672, by decide⟩,⟨22673, by decide⟩,⟨22674, by decide⟩,⟨22675, by decide⟩,⟨22676, by decide⟩,⟨22677, by decide⟩,⟨22678, by decide⟩,⟨22679, by decide⟩,⟨22680, by decide⟩]
def part3 : List (Fin 77381) := [⟨22681, by decide⟩,⟨22682, by decide⟩,⟨22683, by decide⟩,⟨22684, by decide⟩,⟨22685, by decide⟩,⟨22686, by decide⟩,⟨22687, by decide⟩,⟨22688, by decide⟩,⟨22689, by decide⟩,⟨22690, by decide⟩,⟨22691, by decide⟩,⟨22692, by decide⟩,⟨22693, by decide⟩,⟨22694, by decide⟩,⟨22695, by decide⟩,⟨22696, by decide⟩]
def part4 : List (Fin 77381) := [⟨22697, by decide⟩,⟨22698, by decide⟩,⟨22699, by decide⟩,⟨22700, by decide⟩,⟨22701, by decide⟩,⟨22702, by decide⟩,⟨22703, by decide⟩,⟨22704, by decide⟩,⟨22705, by decide⟩,⟨22706, by decide⟩,⟨22707, by decide⟩,⟨22708, by decide⟩,⟨22709, by decide⟩,⟨22710, by decide⟩,⟨22711, by decide⟩,⟨22712, by decide⟩]
def part5 : List (Fin 77381) := [⟨22713, by decide⟩,⟨22714, by decide⟩,⟨22715, by decide⟩,⟨22716, by decide⟩,⟨22717, by decide⟩,⟨22718, by decide⟩,⟨22719, by decide⟩,⟨22720, by decide⟩,⟨22721, by decide⟩,⟨22722, by decide⟩,⟨22723, by decide⟩,⟨22724, by decide⟩,⟨22725, by decide⟩,⟨22726, by decide⟩,⟨22727, by decide⟩,⟨22728, by decide⟩]
def part6 : List (Fin 77381) := [⟨22729, by decide⟩,⟨22730, by decide⟩,⟨22731, by decide⟩,⟨22732, by decide⟩,⟨22733, by decide⟩,⟨22734, by decide⟩,⟨22735, by decide⟩,⟨22736, by decide⟩,⟨22737, by decide⟩,⟨22738, by decide⟩,⟨22739, by decide⟩,⟨22740, by decide⟩,⟨22741, by decide⟩,⟨22742, by decide⟩,⟨22743, by decide⟩,⟨22744, by decide⟩]
def part7 : List (Fin 77381) := [⟨22745, by decide⟩,⟨22746, by decide⟩,⟨22747, by decide⟩,⟨22748, by decide⟩,⟨22749, by decide⟩,⟨22750, by decide⟩,⟨22751, by decide⟩,⟨22752, by decide⟩,⟨22753, by decide⟩,⟨22754, by decide⟩,⟨22755, by decide⟩,⟨22756, by decide⟩,⟨22757, by decide⟩,⟨22758, by decide⟩,⟨22759, by decide⟩,⟨22760, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22633 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22633 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22633
