import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08879`: IDs 8879 … 9006

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8879 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08879
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8879, by decide⟩,⟨8880, by decide⟩,⟨8881, by decide⟩,⟨8882, by decide⟩,⟨8883, by decide⟩,⟨8884, by decide⟩,⟨8885, by decide⟩,⟨8886, by decide⟩,⟨8887, by decide⟩,⟨8888, by decide⟩,⟨8889, by decide⟩,⟨8890, by decide⟩,⟨8891, by decide⟩,⟨8892, by decide⟩,⟨8893, by decide⟩,⟨8894, by decide⟩]
def part1 : List (Fin 77381) := [⟨8895, by decide⟩,⟨8896, by decide⟩,⟨8897, by decide⟩,⟨8898, by decide⟩,⟨8899, by decide⟩,⟨8900, by decide⟩,⟨8901, by decide⟩,⟨8902, by decide⟩,⟨8903, by decide⟩,⟨8904, by decide⟩,⟨8905, by decide⟩,⟨8906, by decide⟩,⟨8907, by decide⟩,⟨8908, by decide⟩,⟨8909, by decide⟩,⟨8910, by decide⟩]
def part2 : List (Fin 77381) := [⟨8911, by decide⟩,⟨8912, by decide⟩,⟨8913, by decide⟩,⟨8914, by decide⟩,⟨8915, by decide⟩,⟨8916, by decide⟩,⟨8917, by decide⟩,⟨8918, by decide⟩,⟨8919, by decide⟩,⟨8920, by decide⟩,⟨8921, by decide⟩,⟨8922, by decide⟩,⟨8923, by decide⟩,⟨8924, by decide⟩,⟨8925, by decide⟩,⟨8926, by decide⟩]
def part3 : List (Fin 77381) := [⟨8927, by decide⟩,⟨8928, by decide⟩,⟨8929, by decide⟩,⟨8930, by decide⟩,⟨8931, by decide⟩,⟨8932, by decide⟩,⟨8933, by decide⟩,⟨8934, by decide⟩,⟨8935, by decide⟩,⟨8936, by decide⟩,⟨8937, by decide⟩,⟨8938, by decide⟩,⟨8939, by decide⟩,⟨8940, by decide⟩,⟨8941, by decide⟩,⟨8942, by decide⟩]
def part4 : List (Fin 77381) := [⟨8943, by decide⟩,⟨8944, by decide⟩,⟨8945, by decide⟩,⟨8946, by decide⟩,⟨8947, by decide⟩,⟨8948, by decide⟩,⟨8949, by decide⟩,⟨8950, by decide⟩,⟨8951, by decide⟩,⟨8952, by decide⟩,⟨8953, by decide⟩,⟨8954, by decide⟩,⟨8955, by decide⟩,⟨8956, by decide⟩,⟨8957, by decide⟩,⟨8958, by decide⟩]
def part5 : List (Fin 77381) := [⟨8959, by decide⟩,⟨8960, by decide⟩,⟨8961, by decide⟩,⟨8962, by decide⟩,⟨8963, by decide⟩,⟨8964, by decide⟩,⟨8965, by decide⟩,⟨8966, by decide⟩,⟨8967, by decide⟩,⟨8968, by decide⟩,⟨8969, by decide⟩,⟨8970, by decide⟩,⟨8971, by decide⟩,⟨8972, by decide⟩,⟨8973, by decide⟩,⟨8974, by decide⟩]
def part6 : List (Fin 77381) := [⟨8975, by decide⟩,⟨8976, by decide⟩,⟨8977, by decide⟩,⟨8978, by decide⟩,⟨8979, by decide⟩,⟨8980, by decide⟩,⟨8981, by decide⟩,⟨8982, by decide⟩,⟨8983, by decide⟩,⟨8984, by decide⟩,⟨8985, by decide⟩,⟨8986, by decide⟩,⟨8987, by decide⟩,⟨8988, by decide⟩,⟨8989, by decide⟩,⟨8990, by decide⟩]
def part7 : List (Fin 77381) := [⟨8991, by decide⟩,⟨8992, by decide⟩,⟨8993, by decide⟩,⟨8994, by decide⟩,⟨8995, by decide⟩,⟨8996, by decide⟩,⟨8997, by decide⟩,⟨8998, by decide⟩,⟨8999, by decide⟩,⟨9000, by decide⟩,⟨9001, by decide⟩,⟨9002, by decide⟩,⟨9003, by decide⟩,⟨9004, by decide⟩,⟨9005, by decide⟩,⟨9006, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8879 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8879 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08879
