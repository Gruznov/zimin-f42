import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_06831`: IDs 6831 … 6958

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6831 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_06831
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6831, by decide⟩,⟨6832, by decide⟩,⟨6833, by decide⟩,⟨6834, by decide⟩,⟨6835, by decide⟩,⟨6836, by decide⟩,⟨6837, by decide⟩,⟨6838, by decide⟩,⟨6839, by decide⟩,⟨6840, by decide⟩,⟨6841, by decide⟩,⟨6842, by decide⟩,⟨6843, by decide⟩,⟨6844, by decide⟩,⟨6845, by decide⟩,⟨6846, by decide⟩]
def part1 : List (Fin 77381) := [⟨6847, by decide⟩,⟨6848, by decide⟩,⟨6849, by decide⟩,⟨6850, by decide⟩,⟨6851, by decide⟩,⟨6852, by decide⟩,⟨6853, by decide⟩,⟨6854, by decide⟩,⟨6855, by decide⟩,⟨6856, by decide⟩,⟨6857, by decide⟩,⟨6858, by decide⟩,⟨6859, by decide⟩,⟨6860, by decide⟩,⟨6861, by decide⟩,⟨6862, by decide⟩]
def part2 : List (Fin 77381) := [⟨6863, by decide⟩,⟨6864, by decide⟩,⟨6865, by decide⟩,⟨6866, by decide⟩,⟨6867, by decide⟩,⟨6868, by decide⟩,⟨6869, by decide⟩,⟨6870, by decide⟩,⟨6871, by decide⟩,⟨6872, by decide⟩,⟨6873, by decide⟩,⟨6874, by decide⟩,⟨6875, by decide⟩,⟨6876, by decide⟩,⟨6877, by decide⟩,⟨6878, by decide⟩]
def part3 : List (Fin 77381) := [⟨6879, by decide⟩,⟨6880, by decide⟩,⟨6881, by decide⟩,⟨6882, by decide⟩,⟨6883, by decide⟩,⟨6884, by decide⟩,⟨6885, by decide⟩,⟨6886, by decide⟩,⟨6887, by decide⟩,⟨6888, by decide⟩,⟨6889, by decide⟩,⟨6890, by decide⟩,⟨6891, by decide⟩,⟨6892, by decide⟩,⟨6893, by decide⟩,⟨6894, by decide⟩]
def part4 : List (Fin 77381) := [⟨6895, by decide⟩,⟨6896, by decide⟩,⟨6897, by decide⟩,⟨6898, by decide⟩,⟨6899, by decide⟩,⟨6900, by decide⟩,⟨6901, by decide⟩,⟨6902, by decide⟩,⟨6903, by decide⟩,⟨6904, by decide⟩,⟨6905, by decide⟩,⟨6906, by decide⟩,⟨6907, by decide⟩,⟨6908, by decide⟩,⟨6909, by decide⟩,⟨6910, by decide⟩]
def part5 : List (Fin 77381) := [⟨6911, by decide⟩,⟨6912, by decide⟩,⟨6913, by decide⟩,⟨6914, by decide⟩,⟨6915, by decide⟩,⟨6916, by decide⟩,⟨6917, by decide⟩,⟨6918, by decide⟩,⟨6919, by decide⟩,⟨6920, by decide⟩,⟨6921, by decide⟩,⟨6922, by decide⟩,⟨6923, by decide⟩,⟨6924, by decide⟩,⟨6925, by decide⟩,⟨6926, by decide⟩]
def part6 : List (Fin 77381) := [⟨6927, by decide⟩,⟨6928, by decide⟩,⟨6929, by decide⟩,⟨6930, by decide⟩,⟨6931, by decide⟩,⟨6932, by decide⟩,⟨6933, by decide⟩,⟨6934, by decide⟩,⟨6935, by decide⟩,⟨6936, by decide⟩,⟨6937, by decide⟩,⟨6938, by decide⟩,⟨6939, by decide⟩,⟨6940, by decide⟩,⟨6941, by decide⟩,⟨6942, by decide⟩]
def part7 : List (Fin 77381) := [⟨6943, by decide⟩,⟨6944, by decide⟩,⟨6945, by decide⟩,⟨6946, by decide⟩,⟨6947, by decide⟩,⟨6948, by decide⟩,⟨6949, by decide⟩,⟨6950, by decide⟩,⟨6951, by decide⟩,⟨6952, by decide⟩,⟨6953, by decide⟩,⟨6954, by decide⟩,⟨6955, by decide⟩,⟨6956, by decide⟩,⟨6957, by decide⟩,⟨6958, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6831 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6831 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_06831
