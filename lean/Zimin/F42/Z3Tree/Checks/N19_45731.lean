import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45731`: IDs 45731 … 45858

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45731 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45731
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45731, by decide⟩,⟨45732, by decide⟩,⟨45733, by decide⟩,⟨45734, by decide⟩,⟨45735, by decide⟩,⟨45736, by decide⟩,⟨45737, by decide⟩,⟨45738, by decide⟩,⟨45739, by decide⟩,⟨45740, by decide⟩,⟨45741, by decide⟩,⟨45742, by decide⟩,⟨45743, by decide⟩,⟨45744, by decide⟩,⟨45745, by decide⟩,⟨45746, by decide⟩]
def part1 : List (Fin 77381) := [⟨45747, by decide⟩,⟨45748, by decide⟩,⟨45749, by decide⟩,⟨45750, by decide⟩,⟨45751, by decide⟩,⟨45752, by decide⟩,⟨45753, by decide⟩,⟨45754, by decide⟩,⟨45755, by decide⟩,⟨45756, by decide⟩,⟨45757, by decide⟩,⟨45758, by decide⟩,⟨45759, by decide⟩,⟨45760, by decide⟩,⟨45761, by decide⟩,⟨45762, by decide⟩]
def part2 : List (Fin 77381) := [⟨45763, by decide⟩,⟨45764, by decide⟩,⟨45765, by decide⟩,⟨45766, by decide⟩,⟨45767, by decide⟩,⟨45768, by decide⟩,⟨45769, by decide⟩,⟨45770, by decide⟩,⟨45771, by decide⟩,⟨45772, by decide⟩,⟨45773, by decide⟩,⟨45774, by decide⟩,⟨45775, by decide⟩,⟨45776, by decide⟩,⟨45777, by decide⟩,⟨45778, by decide⟩]
def part3 : List (Fin 77381) := [⟨45779, by decide⟩,⟨45780, by decide⟩,⟨45781, by decide⟩,⟨45782, by decide⟩,⟨45783, by decide⟩,⟨45784, by decide⟩,⟨45785, by decide⟩,⟨45786, by decide⟩,⟨45787, by decide⟩,⟨45788, by decide⟩,⟨45789, by decide⟩,⟨45790, by decide⟩,⟨45791, by decide⟩,⟨45792, by decide⟩,⟨45793, by decide⟩,⟨45794, by decide⟩]
def part4 : List (Fin 77381) := [⟨45795, by decide⟩,⟨45796, by decide⟩,⟨45797, by decide⟩,⟨45798, by decide⟩,⟨45799, by decide⟩,⟨45800, by decide⟩,⟨45801, by decide⟩,⟨45802, by decide⟩,⟨45803, by decide⟩,⟨45804, by decide⟩,⟨45805, by decide⟩,⟨45806, by decide⟩,⟨45807, by decide⟩,⟨45808, by decide⟩,⟨45809, by decide⟩,⟨45810, by decide⟩]
def part5 : List (Fin 77381) := [⟨45811, by decide⟩,⟨45812, by decide⟩,⟨45813, by decide⟩,⟨45814, by decide⟩,⟨45815, by decide⟩,⟨45816, by decide⟩,⟨45817, by decide⟩,⟨45818, by decide⟩,⟨45819, by decide⟩,⟨45820, by decide⟩,⟨45821, by decide⟩,⟨45822, by decide⟩,⟨45823, by decide⟩,⟨45824, by decide⟩,⟨45825, by decide⟩,⟨45826, by decide⟩]
def part6 : List (Fin 77381) := [⟨45827, by decide⟩,⟨45828, by decide⟩,⟨45829, by decide⟩,⟨45830, by decide⟩,⟨45831, by decide⟩,⟨45832, by decide⟩,⟨45833, by decide⟩,⟨45834, by decide⟩,⟨45835, by decide⟩,⟨45836, by decide⟩,⟨45837, by decide⟩,⟨45838, by decide⟩,⟨45839, by decide⟩,⟨45840, by decide⟩,⟨45841, by decide⟩,⟨45842, by decide⟩]
def part7 : List (Fin 77381) := [⟨45843, by decide⟩,⟨45844, by decide⟩,⟨45845, by decide⟩,⟨45846, by decide⟩,⟨45847, by decide⟩,⟨45848, by decide⟩,⟨45849, by decide⟩,⟨45850, by decide⟩,⟨45851, by decide⟩,⟨45852, by decide⟩,⟨45853, by decide⟩,⟨45854, by decide⟩,⟨45855, by decide⟩,⟨45856, by decide⟩,⟨45857, by decide⟩,⟨45858, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45731 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45731 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45731
