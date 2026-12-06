import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12951`: IDs 12951 … 13078

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12951 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12951
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12951, by decide⟩,⟨12952, by decide⟩,⟨12953, by decide⟩,⟨12954, by decide⟩,⟨12955, by decide⟩,⟨12956, by decide⟩,⟨12957, by decide⟩,⟨12958, by decide⟩,⟨12959, by decide⟩,⟨12960, by decide⟩,⟨12961, by decide⟩,⟨12962, by decide⟩,⟨12963, by decide⟩,⟨12964, by decide⟩,⟨12965, by decide⟩,⟨12966, by decide⟩]
def part1 : List (Fin 77381) := [⟨12967, by decide⟩,⟨12968, by decide⟩,⟨12969, by decide⟩,⟨12970, by decide⟩,⟨12971, by decide⟩,⟨12972, by decide⟩,⟨12973, by decide⟩,⟨12974, by decide⟩,⟨12975, by decide⟩,⟨12976, by decide⟩,⟨12977, by decide⟩,⟨12978, by decide⟩,⟨12979, by decide⟩,⟨12980, by decide⟩,⟨12981, by decide⟩,⟨12982, by decide⟩]
def part2 : List (Fin 77381) := [⟨12983, by decide⟩,⟨12984, by decide⟩,⟨12985, by decide⟩,⟨12986, by decide⟩,⟨12987, by decide⟩,⟨12988, by decide⟩,⟨12989, by decide⟩,⟨12990, by decide⟩,⟨12991, by decide⟩,⟨12992, by decide⟩,⟨12993, by decide⟩,⟨12994, by decide⟩,⟨12995, by decide⟩,⟨12996, by decide⟩,⟨12997, by decide⟩,⟨12998, by decide⟩]
def part3 : List (Fin 77381) := [⟨12999, by decide⟩,⟨13000, by decide⟩,⟨13001, by decide⟩,⟨13002, by decide⟩,⟨13003, by decide⟩,⟨13004, by decide⟩,⟨13005, by decide⟩,⟨13006, by decide⟩,⟨13007, by decide⟩,⟨13008, by decide⟩,⟨13009, by decide⟩,⟨13010, by decide⟩,⟨13011, by decide⟩,⟨13012, by decide⟩,⟨13013, by decide⟩,⟨13014, by decide⟩]
def part4 : List (Fin 77381) := [⟨13015, by decide⟩,⟨13016, by decide⟩,⟨13017, by decide⟩,⟨13018, by decide⟩,⟨13019, by decide⟩,⟨13020, by decide⟩,⟨13021, by decide⟩,⟨13022, by decide⟩,⟨13023, by decide⟩,⟨13024, by decide⟩,⟨13025, by decide⟩,⟨13026, by decide⟩,⟨13027, by decide⟩,⟨13028, by decide⟩,⟨13029, by decide⟩,⟨13030, by decide⟩]
def part5 : List (Fin 77381) := [⟨13031, by decide⟩,⟨13032, by decide⟩,⟨13033, by decide⟩,⟨13034, by decide⟩,⟨13035, by decide⟩,⟨13036, by decide⟩,⟨13037, by decide⟩,⟨13038, by decide⟩,⟨13039, by decide⟩,⟨13040, by decide⟩,⟨13041, by decide⟩,⟨13042, by decide⟩,⟨13043, by decide⟩,⟨13044, by decide⟩,⟨13045, by decide⟩,⟨13046, by decide⟩]
def part6 : List (Fin 77381) := [⟨13047, by decide⟩,⟨13048, by decide⟩,⟨13049, by decide⟩,⟨13050, by decide⟩,⟨13051, by decide⟩,⟨13052, by decide⟩,⟨13053, by decide⟩,⟨13054, by decide⟩,⟨13055, by decide⟩,⟨13056, by decide⟩,⟨13057, by decide⟩,⟨13058, by decide⟩,⟨13059, by decide⟩,⟨13060, by decide⟩,⟨13061, by decide⟩,⟨13062, by decide⟩]
def part7 : List (Fin 77381) := [⟨13063, by decide⟩,⟨13064, by decide⟩,⟨13065, by decide⟩,⟨13066, by decide⟩,⟨13067, by decide⟩,⟨13068, by decide⟩,⟨13069, by decide⟩,⟨13070, by decide⟩,⟨13071, by decide⟩,⟨13072, by decide⟩,⟨13073, by decide⟩,⟨13074, by decide⟩,⟨13075, by decide⟩,⟨13076, by decide⟩,⟨13077, by decide⟩,⟨13078, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12951 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12951 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12951
