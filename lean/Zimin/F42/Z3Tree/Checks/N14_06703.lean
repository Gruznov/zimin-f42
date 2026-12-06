import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_06703`: IDs 6703 … 6830

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6703 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_06703
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6703, by decide⟩,⟨6704, by decide⟩,⟨6705, by decide⟩,⟨6706, by decide⟩,⟨6707, by decide⟩,⟨6708, by decide⟩,⟨6709, by decide⟩,⟨6710, by decide⟩,⟨6711, by decide⟩,⟨6712, by decide⟩,⟨6713, by decide⟩,⟨6714, by decide⟩,⟨6715, by decide⟩,⟨6716, by decide⟩,⟨6717, by decide⟩,⟨6718, by decide⟩]
def part1 : List (Fin 77381) := [⟨6719, by decide⟩,⟨6720, by decide⟩,⟨6721, by decide⟩,⟨6722, by decide⟩,⟨6723, by decide⟩,⟨6724, by decide⟩,⟨6725, by decide⟩,⟨6726, by decide⟩,⟨6727, by decide⟩,⟨6728, by decide⟩,⟨6729, by decide⟩,⟨6730, by decide⟩,⟨6731, by decide⟩,⟨6732, by decide⟩,⟨6733, by decide⟩,⟨6734, by decide⟩]
def part2 : List (Fin 77381) := [⟨6735, by decide⟩,⟨6736, by decide⟩,⟨6737, by decide⟩,⟨6738, by decide⟩,⟨6739, by decide⟩,⟨6740, by decide⟩,⟨6741, by decide⟩,⟨6742, by decide⟩,⟨6743, by decide⟩,⟨6744, by decide⟩,⟨6745, by decide⟩,⟨6746, by decide⟩,⟨6747, by decide⟩,⟨6748, by decide⟩,⟨6749, by decide⟩,⟨6750, by decide⟩]
def part3 : List (Fin 77381) := [⟨6751, by decide⟩,⟨6752, by decide⟩,⟨6753, by decide⟩,⟨6754, by decide⟩,⟨6755, by decide⟩,⟨6756, by decide⟩,⟨6757, by decide⟩,⟨6758, by decide⟩,⟨6759, by decide⟩,⟨6760, by decide⟩,⟨6761, by decide⟩,⟨6762, by decide⟩,⟨6763, by decide⟩,⟨6764, by decide⟩,⟨6765, by decide⟩,⟨6766, by decide⟩]
def part4 : List (Fin 77381) := [⟨6767, by decide⟩,⟨6768, by decide⟩,⟨6769, by decide⟩,⟨6770, by decide⟩,⟨6771, by decide⟩,⟨6772, by decide⟩,⟨6773, by decide⟩,⟨6774, by decide⟩,⟨6775, by decide⟩,⟨6776, by decide⟩,⟨6777, by decide⟩,⟨6778, by decide⟩,⟨6779, by decide⟩,⟨6780, by decide⟩,⟨6781, by decide⟩,⟨6782, by decide⟩]
def part5 : List (Fin 77381) := [⟨6783, by decide⟩,⟨6784, by decide⟩,⟨6785, by decide⟩,⟨6786, by decide⟩,⟨6787, by decide⟩,⟨6788, by decide⟩,⟨6789, by decide⟩,⟨6790, by decide⟩,⟨6791, by decide⟩,⟨6792, by decide⟩,⟨6793, by decide⟩,⟨6794, by decide⟩,⟨6795, by decide⟩,⟨6796, by decide⟩,⟨6797, by decide⟩,⟨6798, by decide⟩]
def part6 : List (Fin 77381) := [⟨6799, by decide⟩,⟨6800, by decide⟩,⟨6801, by decide⟩,⟨6802, by decide⟩,⟨6803, by decide⟩,⟨6804, by decide⟩,⟨6805, by decide⟩,⟨6806, by decide⟩,⟨6807, by decide⟩,⟨6808, by decide⟩,⟨6809, by decide⟩,⟨6810, by decide⟩,⟨6811, by decide⟩,⟨6812, by decide⟩,⟨6813, by decide⟩,⟨6814, by decide⟩]
def part7 : List (Fin 77381) := [⟨6815, by decide⟩,⟨6816, by decide⟩,⟨6817, by decide⟩,⟨6818, by decide⟩,⟨6819, by decide⟩,⟨6820, by decide⟩,⟨6821, by decide⟩,⟨6822, by decide⟩,⟨6823, by decide⟩,⟨6824, by decide⟩,⟨6825, by decide⟩,⟨6826, by decide⟩,⟨6827, by decide⟩,⟨6828, by decide⟩,⟨6829, by decide⟩,⟨6830, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6703 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6703 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_06703
