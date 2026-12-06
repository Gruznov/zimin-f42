import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40867`: IDs 40867 … 40994

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40867 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40867
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40867, by decide⟩,⟨40868, by decide⟩,⟨40869, by decide⟩,⟨40870, by decide⟩,⟨40871, by decide⟩,⟨40872, by decide⟩,⟨40873, by decide⟩,⟨40874, by decide⟩,⟨40875, by decide⟩,⟨40876, by decide⟩,⟨40877, by decide⟩,⟨40878, by decide⟩,⟨40879, by decide⟩,⟨40880, by decide⟩,⟨40881, by decide⟩,⟨40882, by decide⟩]
def part1 : List (Fin 77381) := [⟨40883, by decide⟩,⟨40884, by decide⟩,⟨40885, by decide⟩,⟨40886, by decide⟩,⟨40887, by decide⟩,⟨40888, by decide⟩,⟨40889, by decide⟩,⟨40890, by decide⟩,⟨40891, by decide⟩,⟨40892, by decide⟩,⟨40893, by decide⟩,⟨40894, by decide⟩,⟨40895, by decide⟩,⟨40896, by decide⟩,⟨40897, by decide⟩,⟨40898, by decide⟩]
def part2 : List (Fin 77381) := [⟨40899, by decide⟩,⟨40900, by decide⟩,⟨40901, by decide⟩,⟨40902, by decide⟩,⟨40903, by decide⟩,⟨40904, by decide⟩,⟨40905, by decide⟩,⟨40906, by decide⟩,⟨40907, by decide⟩,⟨40908, by decide⟩,⟨40909, by decide⟩,⟨40910, by decide⟩,⟨40911, by decide⟩,⟨40912, by decide⟩,⟨40913, by decide⟩,⟨40914, by decide⟩]
def part3 : List (Fin 77381) := [⟨40915, by decide⟩,⟨40916, by decide⟩,⟨40917, by decide⟩,⟨40918, by decide⟩,⟨40919, by decide⟩,⟨40920, by decide⟩,⟨40921, by decide⟩,⟨40922, by decide⟩,⟨40923, by decide⟩,⟨40924, by decide⟩,⟨40925, by decide⟩,⟨40926, by decide⟩,⟨40927, by decide⟩,⟨40928, by decide⟩,⟨40929, by decide⟩,⟨40930, by decide⟩]
def part4 : List (Fin 77381) := [⟨40931, by decide⟩,⟨40932, by decide⟩,⟨40933, by decide⟩,⟨40934, by decide⟩,⟨40935, by decide⟩,⟨40936, by decide⟩,⟨40937, by decide⟩,⟨40938, by decide⟩,⟨40939, by decide⟩,⟨40940, by decide⟩,⟨40941, by decide⟩,⟨40942, by decide⟩,⟨40943, by decide⟩,⟨40944, by decide⟩,⟨40945, by decide⟩,⟨40946, by decide⟩]
def part5 : List (Fin 77381) := [⟨40947, by decide⟩,⟨40948, by decide⟩,⟨40949, by decide⟩,⟨40950, by decide⟩,⟨40951, by decide⟩,⟨40952, by decide⟩,⟨40953, by decide⟩,⟨40954, by decide⟩,⟨40955, by decide⟩,⟨40956, by decide⟩,⟨40957, by decide⟩,⟨40958, by decide⟩,⟨40959, by decide⟩,⟨40960, by decide⟩,⟨40961, by decide⟩,⟨40962, by decide⟩]
def part6 : List (Fin 77381) := [⟨40963, by decide⟩,⟨40964, by decide⟩,⟨40965, by decide⟩,⟨40966, by decide⟩,⟨40967, by decide⟩,⟨40968, by decide⟩,⟨40969, by decide⟩,⟨40970, by decide⟩,⟨40971, by decide⟩,⟨40972, by decide⟩,⟨40973, by decide⟩,⟨40974, by decide⟩,⟨40975, by decide⟩,⟨40976, by decide⟩,⟨40977, by decide⟩,⟨40978, by decide⟩]
def part7 : List (Fin 77381) := [⟨40979, by decide⟩,⟨40980, by decide⟩,⟨40981, by decide⟩,⟨40982, by decide⟩,⟨40983, by decide⟩,⟨40984, by decide⟩,⟨40985, by decide⟩,⟨40986, by decide⟩,⟨40987, by decide⟩,⟨40988, by decide⟩,⟨40989, by decide⟩,⟨40990, by decide⟩,⟨40991, by decide⟩,⟨40992, by decide⟩,⟨40993, by decide⟩,⟨40994, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40867 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40867 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40867
