import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_62787`: IDs 62787 … 62914

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62787 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_62787
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62787, by decide⟩,⟨62788, by decide⟩,⟨62789, by decide⟩,⟨62790, by decide⟩,⟨62791, by decide⟩,⟨62792, by decide⟩,⟨62793, by decide⟩,⟨62794, by decide⟩,⟨62795, by decide⟩,⟨62796, by decide⟩,⟨62797, by decide⟩,⟨62798, by decide⟩,⟨62799, by decide⟩,⟨62800, by decide⟩,⟨62801, by decide⟩,⟨62802, by decide⟩]
def part1 : List (Fin 77381) := [⟨62803, by decide⟩,⟨62804, by decide⟩,⟨62805, by decide⟩,⟨62806, by decide⟩,⟨62807, by decide⟩,⟨62808, by decide⟩,⟨62809, by decide⟩,⟨62810, by decide⟩,⟨62811, by decide⟩,⟨62812, by decide⟩,⟨62813, by decide⟩,⟨62814, by decide⟩,⟨62815, by decide⟩,⟨62816, by decide⟩,⟨62817, by decide⟩,⟨62818, by decide⟩]
def part2 : List (Fin 77381) := [⟨62819, by decide⟩,⟨62820, by decide⟩,⟨62821, by decide⟩,⟨62822, by decide⟩,⟨62823, by decide⟩,⟨62824, by decide⟩,⟨62825, by decide⟩,⟨62826, by decide⟩,⟨62827, by decide⟩,⟨62828, by decide⟩,⟨62829, by decide⟩,⟨62830, by decide⟩,⟨62831, by decide⟩,⟨62832, by decide⟩,⟨62833, by decide⟩,⟨62834, by decide⟩]
def part3 : List (Fin 77381) := [⟨62835, by decide⟩,⟨62836, by decide⟩,⟨62837, by decide⟩,⟨62838, by decide⟩,⟨62839, by decide⟩,⟨62840, by decide⟩,⟨62841, by decide⟩,⟨62842, by decide⟩,⟨62843, by decide⟩,⟨62844, by decide⟩,⟨62845, by decide⟩,⟨62846, by decide⟩,⟨62847, by decide⟩,⟨62848, by decide⟩,⟨62849, by decide⟩,⟨62850, by decide⟩]
def part4 : List (Fin 77381) := [⟨62851, by decide⟩,⟨62852, by decide⟩,⟨62853, by decide⟩,⟨62854, by decide⟩,⟨62855, by decide⟩,⟨62856, by decide⟩,⟨62857, by decide⟩,⟨62858, by decide⟩,⟨62859, by decide⟩,⟨62860, by decide⟩,⟨62861, by decide⟩,⟨62862, by decide⟩,⟨62863, by decide⟩,⟨62864, by decide⟩,⟨62865, by decide⟩,⟨62866, by decide⟩]
def part5 : List (Fin 77381) := [⟨62867, by decide⟩,⟨62868, by decide⟩,⟨62869, by decide⟩,⟨62870, by decide⟩,⟨62871, by decide⟩,⟨62872, by decide⟩,⟨62873, by decide⟩,⟨62874, by decide⟩,⟨62875, by decide⟩,⟨62876, by decide⟩,⟨62877, by decide⟩,⟨62878, by decide⟩,⟨62879, by decide⟩,⟨62880, by decide⟩,⟨62881, by decide⟩,⟨62882, by decide⟩]
def part6 : List (Fin 77381) := [⟨62883, by decide⟩,⟨62884, by decide⟩,⟨62885, by decide⟩,⟨62886, by decide⟩,⟨62887, by decide⟩,⟨62888, by decide⟩,⟨62889, by decide⟩,⟨62890, by decide⟩,⟨62891, by decide⟩,⟨62892, by decide⟩,⟨62893, by decide⟩,⟨62894, by decide⟩,⟨62895, by decide⟩,⟨62896, by decide⟩,⟨62897, by decide⟩,⟨62898, by decide⟩]
def part7 : List (Fin 77381) := [⟨62899, by decide⟩,⟨62900, by decide⟩,⟨62901, by decide⟩,⟨62902, by decide⟩,⟨62903, by decide⟩,⟨62904, by decide⟩,⟨62905, by decide⟩,⟨62906, by decide⟩,⟨62907, by decide⟩,⟨62908, by decide⟩,⟨62909, by decide⟩,⟨62910, by decide⟩,⟨62911, by decide⟩,⟨62912, by decide⟩,⟨62913, by decide⟩,⟨62914, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62787 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62787 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_62787
