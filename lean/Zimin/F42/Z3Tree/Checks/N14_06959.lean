import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_06959`: IDs 6959 … 7086

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6959 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_06959
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6959, by decide⟩,⟨6960, by decide⟩,⟨6961, by decide⟩,⟨6962, by decide⟩,⟨6963, by decide⟩,⟨6964, by decide⟩,⟨6965, by decide⟩,⟨6966, by decide⟩,⟨6967, by decide⟩,⟨6968, by decide⟩,⟨6969, by decide⟩,⟨6970, by decide⟩,⟨6971, by decide⟩,⟨6972, by decide⟩,⟨6973, by decide⟩,⟨6974, by decide⟩]
def part1 : List (Fin 77381) := [⟨6975, by decide⟩,⟨6976, by decide⟩,⟨6977, by decide⟩,⟨6978, by decide⟩,⟨6979, by decide⟩,⟨6980, by decide⟩,⟨6981, by decide⟩,⟨6982, by decide⟩,⟨6983, by decide⟩,⟨6984, by decide⟩,⟨6985, by decide⟩,⟨6986, by decide⟩,⟨6987, by decide⟩,⟨6988, by decide⟩,⟨6989, by decide⟩,⟨6990, by decide⟩]
def part2 : List (Fin 77381) := [⟨6991, by decide⟩,⟨6992, by decide⟩,⟨6993, by decide⟩,⟨6994, by decide⟩,⟨6995, by decide⟩,⟨6996, by decide⟩,⟨6997, by decide⟩,⟨6998, by decide⟩,⟨6999, by decide⟩,⟨7000, by decide⟩,⟨7001, by decide⟩,⟨7002, by decide⟩,⟨7003, by decide⟩,⟨7004, by decide⟩,⟨7005, by decide⟩,⟨7006, by decide⟩]
def part3 : List (Fin 77381) := [⟨7007, by decide⟩,⟨7008, by decide⟩,⟨7009, by decide⟩,⟨7010, by decide⟩,⟨7011, by decide⟩,⟨7012, by decide⟩,⟨7013, by decide⟩,⟨7014, by decide⟩,⟨7015, by decide⟩,⟨7016, by decide⟩,⟨7017, by decide⟩,⟨7018, by decide⟩,⟨7019, by decide⟩,⟨7020, by decide⟩,⟨7021, by decide⟩,⟨7022, by decide⟩]
def part4 : List (Fin 77381) := [⟨7023, by decide⟩,⟨7024, by decide⟩,⟨7025, by decide⟩,⟨7026, by decide⟩,⟨7027, by decide⟩,⟨7028, by decide⟩,⟨7029, by decide⟩,⟨7030, by decide⟩,⟨7031, by decide⟩,⟨7032, by decide⟩,⟨7033, by decide⟩,⟨7034, by decide⟩,⟨7035, by decide⟩,⟨7036, by decide⟩,⟨7037, by decide⟩,⟨7038, by decide⟩]
def part5 : List (Fin 77381) := [⟨7039, by decide⟩,⟨7040, by decide⟩,⟨7041, by decide⟩,⟨7042, by decide⟩,⟨7043, by decide⟩,⟨7044, by decide⟩,⟨7045, by decide⟩,⟨7046, by decide⟩,⟨7047, by decide⟩,⟨7048, by decide⟩,⟨7049, by decide⟩,⟨7050, by decide⟩,⟨7051, by decide⟩,⟨7052, by decide⟩,⟨7053, by decide⟩,⟨7054, by decide⟩]
def part6 : List (Fin 77381) := [⟨7055, by decide⟩,⟨7056, by decide⟩,⟨7057, by decide⟩,⟨7058, by decide⟩,⟨7059, by decide⟩,⟨7060, by decide⟩,⟨7061, by decide⟩,⟨7062, by decide⟩,⟨7063, by decide⟩,⟨7064, by decide⟩,⟨7065, by decide⟩,⟨7066, by decide⟩,⟨7067, by decide⟩,⟨7068, by decide⟩,⟨7069, by decide⟩,⟨7070, by decide⟩]
def part7 : List (Fin 77381) := [⟨7071, by decide⟩,⟨7072, by decide⟩,⟨7073, by decide⟩,⟨7074, by decide⟩,⟨7075, by decide⟩,⟨7076, by decide⟩,⟨7077, by decide⟩,⟨7078, by decide⟩,⟨7079, by decide⟩,⟨7080, by decide⟩,⟨7081, by decide⟩,⟨7082, by decide⟩,⟨7083, by decide⟩,⟨7084, by decide⟩,⟨7085, by decide⟩,⟨7086, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6959 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6959 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_06959
