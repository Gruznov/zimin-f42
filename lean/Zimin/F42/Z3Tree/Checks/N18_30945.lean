import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30945`: IDs 30945 … 31072

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30945 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30945
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30945, by decide⟩,⟨30946, by decide⟩,⟨30947, by decide⟩,⟨30948, by decide⟩,⟨30949, by decide⟩,⟨30950, by decide⟩,⟨30951, by decide⟩,⟨30952, by decide⟩,⟨30953, by decide⟩,⟨30954, by decide⟩,⟨30955, by decide⟩,⟨30956, by decide⟩,⟨30957, by decide⟩,⟨30958, by decide⟩,⟨30959, by decide⟩,⟨30960, by decide⟩]
def part1 : List (Fin 77381) := [⟨30961, by decide⟩,⟨30962, by decide⟩,⟨30963, by decide⟩,⟨30964, by decide⟩,⟨30965, by decide⟩,⟨30966, by decide⟩,⟨30967, by decide⟩,⟨30968, by decide⟩,⟨30969, by decide⟩,⟨30970, by decide⟩,⟨30971, by decide⟩,⟨30972, by decide⟩,⟨30973, by decide⟩,⟨30974, by decide⟩,⟨30975, by decide⟩,⟨30976, by decide⟩]
def part2 : List (Fin 77381) := [⟨30977, by decide⟩,⟨30978, by decide⟩,⟨30979, by decide⟩,⟨30980, by decide⟩,⟨30981, by decide⟩,⟨30982, by decide⟩,⟨30983, by decide⟩,⟨30984, by decide⟩,⟨30985, by decide⟩,⟨30986, by decide⟩,⟨30987, by decide⟩,⟨30988, by decide⟩,⟨30989, by decide⟩,⟨30990, by decide⟩,⟨30991, by decide⟩,⟨30992, by decide⟩]
def part3 : List (Fin 77381) := [⟨30993, by decide⟩,⟨30994, by decide⟩,⟨30995, by decide⟩,⟨30996, by decide⟩,⟨30997, by decide⟩,⟨30998, by decide⟩,⟨30999, by decide⟩,⟨31000, by decide⟩,⟨31001, by decide⟩,⟨31002, by decide⟩,⟨31003, by decide⟩,⟨31004, by decide⟩,⟨31005, by decide⟩,⟨31006, by decide⟩,⟨31007, by decide⟩,⟨31008, by decide⟩]
def part4 : List (Fin 77381) := [⟨31009, by decide⟩,⟨31010, by decide⟩,⟨31011, by decide⟩,⟨31012, by decide⟩,⟨31013, by decide⟩,⟨31014, by decide⟩,⟨31015, by decide⟩,⟨31016, by decide⟩,⟨31017, by decide⟩,⟨31018, by decide⟩,⟨31019, by decide⟩,⟨31020, by decide⟩,⟨31021, by decide⟩,⟨31022, by decide⟩,⟨31023, by decide⟩,⟨31024, by decide⟩]
def part5 : List (Fin 77381) := [⟨31025, by decide⟩,⟨31026, by decide⟩,⟨31027, by decide⟩,⟨31028, by decide⟩,⟨31029, by decide⟩,⟨31030, by decide⟩,⟨31031, by decide⟩,⟨31032, by decide⟩,⟨31033, by decide⟩,⟨31034, by decide⟩,⟨31035, by decide⟩,⟨31036, by decide⟩,⟨31037, by decide⟩,⟨31038, by decide⟩,⟨31039, by decide⟩,⟨31040, by decide⟩]
def part6 : List (Fin 77381) := [⟨31041, by decide⟩,⟨31042, by decide⟩,⟨31043, by decide⟩,⟨31044, by decide⟩,⟨31045, by decide⟩,⟨31046, by decide⟩,⟨31047, by decide⟩,⟨31048, by decide⟩,⟨31049, by decide⟩,⟨31050, by decide⟩,⟨31051, by decide⟩,⟨31052, by decide⟩,⟨31053, by decide⟩,⟨31054, by decide⟩,⟨31055, by decide⟩,⟨31056, by decide⟩]
def part7 : List (Fin 77381) := [⟨31057, by decide⟩,⟨31058, by decide⟩,⟨31059, by decide⟩,⟨31060, by decide⟩,⟨31061, by decide⟩,⟨31062, by decide⟩,⟨31063, by decide⟩,⟨31064, by decide⟩,⟨31065, by decide⟩,⟨31066, by decide⟩,⟨31067, by decide⟩,⟨31068, by decide⟩,⟨31069, by decide⟩,⟨31070, by decide⟩,⟨31071, by decide⟩,⟨31072, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30945 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30945 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30945
