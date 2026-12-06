import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_72775`: IDs 72775 … 72902

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72775 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_72775
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72775, by decide⟩,⟨72776, by decide⟩,⟨72777, by decide⟩,⟨72778, by decide⟩,⟨72779, by decide⟩,⟨72780, by decide⟩,⟨72781, by decide⟩,⟨72782, by decide⟩,⟨72783, by decide⟩,⟨72784, by decide⟩,⟨72785, by decide⟩,⟨72786, by decide⟩,⟨72787, by decide⟩,⟨72788, by decide⟩,⟨72789, by decide⟩,⟨72790, by decide⟩]
def part1 : List (Fin 77381) := [⟨72791, by decide⟩,⟨72792, by decide⟩,⟨72793, by decide⟩,⟨72794, by decide⟩,⟨72795, by decide⟩,⟨72796, by decide⟩,⟨72797, by decide⟩,⟨72798, by decide⟩,⟨72799, by decide⟩,⟨72800, by decide⟩,⟨72801, by decide⟩,⟨72802, by decide⟩,⟨72803, by decide⟩,⟨72804, by decide⟩,⟨72805, by decide⟩,⟨72806, by decide⟩]
def part2 : List (Fin 77381) := [⟨72807, by decide⟩,⟨72808, by decide⟩,⟨72809, by decide⟩,⟨72810, by decide⟩,⟨72811, by decide⟩,⟨72812, by decide⟩,⟨72813, by decide⟩,⟨72814, by decide⟩,⟨72815, by decide⟩,⟨72816, by decide⟩,⟨72817, by decide⟩,⟨72818, by decide⟩,⟨72819, by decide⟩,⟨72820, by decide⟩,⟨72821, by decide⟩,⟨72822, by decide⟩]
def part3 : List (Fin 77381) := [⟨72823, by decide⟩,⟨72824, by decide⟩,⟨72825, by decide⟩,⟨72826, by decide⟩,⟨72827, by decide⟩,⟨72828, by decide⟩,⟨72829, by decide⟩,⟨72830, by decide⟩,⟨72831, by decide⟩,⟨72832, by decide⟩,⟨72833, by decide⟩,⟨72834, by decide⟩,⟨72835, by decide⟩,⟨72836, by decide⟩,⟨72837, by decide⟩,⟨72838, by decide⟩]
def part4 : List (Fin 77381) := [⟨72839, by decide⟩,⟨72840, by decide⟩,⟨72841, by decide⟩,⟨72842, by decide⟩,⟨72843, by decide⟩,⟨72844, by decide⟩,⟨72845, by decide⟩,⟨72846, by decide⟩,⟨72847, by decide⟩,⟨72848, by decide⟩,⟨72849, by decide⟩,⟨72850, by decide⟩,⟨72851, by decide⟩,⟨72852, by decide⟩,⟨72853, by decide⟩,⟨72854, by decide⟩]
def part5 : List (Fin 77381) := [⟨72855, by decide⟩,⟨72856, by decide⟩,⟨72857, by decide⟩,⟨72858, by decide⟩,⟨72859, by decide⟩,⟨72860, by decide⟩,⟨72861, by decide⟩,⟨72862, by decide⟩,⟨72863, by decide⟩,⟨72864, by decide⟩,⟨72865, by decide⟩,⟨72866, by decide⟩,⟨72867, by decide⟩,⟨72868, by decide⟩,⟨72869, by decide⟩,⟨72870, by decide⟩]
def part6 : List (Fin 77381) := [⟨72871, by decide⟩,⟨72872, by decide⟩,⟨72873, by decide⟩,⟨72874, by decide⟩,⟨72875, by decide⟩,⟨72876, by decide⟩,⟨72877, by decide⟩,⟨72878, by decide⟩,⟨72879, by decide⟩,⟨72880, by decide⟩,⟨72881, by decide⟩,⟨72882, by decide⟩,⟨72883, by decide⟩,⟨72884, by decide⟩,⟨72885, by decide⟩,⟨72886, by decide⟩]
def part7 : List (Fin 77381) := [⟨72887, by decide⟩,⟨72888, by decide⟩,⟨72889, by decide⟩,⟨72890, by decide⟩,⟨72891, by decide⟩,⟨72892, by decide⟩,⟨72893, by decide⟩,⟨72894, by decide⟩,⟨72895, by decide⟩,⟨72896, by decide⟩,⟨72897, by decide⟩,⟨72898, by decide⟩,⟨72899, by decide⟩,⟨72900, by decide⟩,⟨72901, by decide⟩,⟨72902, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72775 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72775 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_72775
