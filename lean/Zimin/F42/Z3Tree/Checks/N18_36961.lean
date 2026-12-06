import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36961`: IDs 36961 … 37088

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36961 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36961
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36961, by decide⟩,⟨36962, by decide⟩,⟨36963, by decide⟩,⟨36964, by decide⟩,⟨36965, by decide⟩,⟨36966, by decide⟩,⟨36967, by decide⟩,⟨36968, by decide⟩,⟨36969, by decide⟩,⟨36970, by decide⟩,⟨36971, by decide⟩,⟨36972, by decide⟩,⟨36973, by decide⟩,⟨36974, by decide⟩,⟨36975, by decide⟩,⟨36976, by decide⟩]
def part1 : List (Fin 77381) := [⟨36977, by decide⟩,⟨36978, by decide⟩,⟨36979, by decide⟩,⟨36980, by decide⟩,⟨36981, by decide⟩,⟨36982, by decide⟩,⟨36983, by decide⟩,⟨36984, by decide⟩,⟨36985, by decide⟩,⟨36986, by decide⟩,⟨36987, by decide⟩,⟨36988, by decide⟩,⟨36989, by decide⟩,⟨36990, by decide⟩,⟨36991, by decide⟩,⟨36992, by decide⟩]
def part2 : List (Fin 77381) := [⟨36993, by decide⟩,⟨36994, by decide⟩,⟨36995, by decide⟩,⟨36996, by decide⟩,⟨36997, by decide⟩,⟨36998, by decide⟩,⟨36999, by decide⟩,⟨37000, by decide⟩,⟨37001, by decide⟩,⟨37002, by decide⟩,⟨37003, by decide⟩,⟨37004, by decide⟩,⟨37005, by decide⟩,⟨37006, by decide⟩,⟨37007, by decide⟩,⟨37008, by decide⟩]
def part3 : List (Fin 77381) := [⟨37009, by decide⟩,⟨37010, by decide⟩,⟨37011, by decide⟩,⟨37012, by decide⟩,⟨37013, by decide⟩,⟨37014, by decide⟩,⟨37015, by decide⟩,⟨37016, by decide⟩,⟨37017, by decide⟩,⟨37018, by decide⟩,⟨37019, by decide⟩,⟨37020, by decide⟩,⟨37021, by decide⟩,⟨37022, by decide⟩,⟨37023, by decide⟩,⟨37024, by decide⟩]
def part4 : List (Fin 77381) := [⟨37025, by decide⟩,⟨37026, by decide⟩,⟨37027, by decide⟩,⟨37028, by decide⟩,⟨37029, by decide⟩,⟨37030, by decide⟩,⟨37031, by decide⟩,⟨37032, by decide⟩,⟨37033, by decide⟩,⟨37034, by decide⟩,⟨37035, by decide⟩,⟨37036, by decide⟩,⟨37037, by decide⟩,⟨37038, by decide⟩,⟨37039, by decide⟩,⟨37040, by decide⟩]
def part5 : List (Fin 77381) := [⟨37041, by decide⟩,⟨37042, by decide⟩,⟨37043, by decide⟩,⟨37044, by decide⟩,⟨37045, by decide⟩,⟨37046, by decide⟩,⟨37047, by decide⟩,⟨37048, by decide⟩,⟨37049, by decide⟩,⟨37050, by decide⟩,⟨37051, by decide⟩,⟨37052, by decide⟩,⟨37053, by decide⟩,⟨37054, by decide⟩,⟨37055, by decide⟩,⟨37056, by decide⟩]
def part6 : List (Fin 77381) := [⟨37057, by decide⟩,⟨37058, by decide⟩,⟨37059, by decide⟩,⟨37060, by decide⟩,⟨37061, by decide⟩,⟨37062, by decide⟩,⟨37063, by decide⟩,⟨37064, by decide⟩,⟨37065, by decide⟩,⟨37066, by decide⟩,⟨37067, by decide⟩,⟨37068, by decide⟩,⟨37069, by decide⟩,⟨37070, by decide⟩,⟨37071, by decide⟩,⟨37072, by decide⟩]
def part7 : List (Fin 77381) := [⟨37073, by decide⟩,⟨37074, by decide⟩,⟨37075, by decide⟩,⟨37076, by decide⟩,⟨37077, by decide⟩,⟨37078, by decide⟩,⟨37079, by decide⟩,⟨37080, by decide⟩,⟨37081, by decide⟩,⟨37082, by decide⟩,⟨37083, by decide⟩,⟨37084, by decide⟩,⟨37085, by decide⟩,⟨37086, by decide⟩,⟨37087, by decide⟩,⟨37088, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36961 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36961 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36961
