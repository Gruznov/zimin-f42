import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71771`: IDs 71771 … 71898

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71771 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71771
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71771, by decide⟩,⟨71772, by decide⟩,⟨71773, by decide⟩,⟨71774, by decide⟩,⟨71775, by decide⟩,⟨71776, by decide⟩,⟨71777, by decide⟩,⟨71778, by decide⟩,⟨71779, by decide⟩,⟨71780, by decide⟩,⟨71781, by decide⟩,⟨71782, by decide⟩,⟨71783, by decide⟩,⟨71784, by decide⟩,⟨71785, by decide⟩,⟨71786, by decide⟩]
def part1 : List (Fin 77381) := [⟨71787, by decide⟩,⟨71788, by decide⟩,⟨71789, by decide⟩,⟨71790, by decide⟩,⟨71791, by decide⟩,⟨71792, by decide⟩,⟨71793, by decide⟩,⟨71794, by decide⟩,⟨71795, by decide⟩,⟨71796, by decide⟩,⟨71797, by decide⟩,⟨71798, by decide⟩,⟨71799, by decide⟩,⟨71800, by decide⟩,⟨71801, by decide⟩,⟨71802, by decide⟩]
def part2 : List (Fin 77381) := [⟨71803, by decide⟩,⟨71804, by decide⟩,⟨71805, by decide⟩,⟨71806, by decide⟩,⟨71807, by decide⟩,⟨71808, by decide⟩,⟨71809, by decide⟩,⟨71810, by decide⟩,⟨71811, by decide⟩,⟨71812, by decide⟩,⟨71813, by decide⟩,⟨71814, by decide⟩,⟨71815, by decide⟩,⟨71816, by decide⟩,⟨71817, by decide⟩,⟨71818, by decide⟩]
def part3 : List (Fin 77381) := [⟨71819, by decide⟩,⟨71820, by decide⟩,⟨71821, by decide⟩,⟨71822, by decide⟩,⟨71823, by decide⟩,⟨71824, by decide⟩,⟨71825, by decide⟩,⟨71826, by decide⟩,⟨71827, by decide⟩,⟨71828, by decide⟩,⟨71829, by decide⟩,⟨71830, by decide⟩,⟨71831, by decide⟩,⟨71832, by decide⟩,⟨71833, by decide⟩,⟨71834, by decide⟩]
def part4 : List (Fin 77381) := [⟨71835, by decide⟩,⟨71836, by decide⟩,⟨71837, by decide⟩,⟨71838, by decide⟩,⟨71839, by decide⟩,⟨71840, by decide⟩,⟨71841, by decide⟩,⟨71842, by decide⟩,⟨71843, by decide⟩,⟨71844, by decide⟩,⟨71845, by decide⟩,⟨71846, by decide⟩,⟨71847, by decide⟩,⟨71848, by decide⟩,⟨71849, by decide⟩,⟨71850, by decide⟩]
def part5 : List (Fin 77381) := [⟨71851, by decide⟩,⟨71852, by decide⟩,⟨71853, by decide⟩,⟨71854, by decide⟩,⟨71855, by decide⟩,⟨71856, by decide⟩,⟨71857, by decide⟩,⟨71858, by decide⟩,⟨71859, by decide⟩,⟨71860, by decide⟩,⟨71861, by decide⟩,⟨71862, by decide⟩,⟨71863, by decide⟩,⟨71864, by decide⟩,⟨71865, by decide⟩,⟨71866, by decide⟩]
def part6 : List (Fin 77381) := [⟨71867, by decide⟩,⟨71868, by decide⟩,⟨71869, by decide⟩,⟨71870, by decide⟩,⟨71871, by decide⟩,⟨71872, by decide⟩,⟨71873, by decide⟩,⟨71874, by decide⟩,⟨71875, by decide⟩,⟨71876, by decide⟩,⟨71877, by decide⟩,⟨71878, by decide⟩,⟨71879, by decide⟩,⟨71880, by decide⟩,⟨71881, by decide⟩,⟨71882, by decide⟩]
def part7 : List (Fin 77381) := [⟨71883, by decide⟩,⟨71884, by decide⟩,⟨71885, by decide⟩,⟨71886, by decide⟩,⟨71887, by decide⟩,⟨71888, by decide⟩,⟨71889, by decide⟩,⟨71890, by decide⟩,⟨71891, by decide⟩,⟨71892, by decide⟩,⟨71893, by decide⟩,⟨71894, by decide⟩,⟨71895, by decide⟩,⟨71896, by decide⟩,⟨71897, by decide⟩,⟨71898, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71771 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71771 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71771
