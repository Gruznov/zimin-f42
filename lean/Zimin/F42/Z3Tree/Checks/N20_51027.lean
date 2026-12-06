import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51027`: IDs 51027 … 51154

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51027 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51027
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51027, by decide⟩,⟨51028, by decide⟩,⟨51029, by decide⟩,⟨51030, by decide⟩,⟨51031, by decide⟩,⟨51032, by decide⟩,⟨51033, by decide⟩,⟨51034, by decide⟩,⟨51035, by decide⟩,⟨51036, by decide⟩,⟨51037, by decide⟩,⟨51038, by decide⟩,⟨51039, by decide⟩,⟨51040, by decide⟩,⟨51041, by decide⟩,⟨51042, by decide⟩]
def part1 : List (Fin 77381) := [⟨51043, by decide⟩,⟨51044, by decide⟩,⟨51045, by decide⟩,⟨51046, by decide⟩,⟨51047, by decide⟩,⟨51048, by decide⟩,⟨51049, by decide⟩,⟨51050, by decide⟩,⟨51051, by decide⟩,⟨51052, by decide⟩,⟨51053, by decide⟩,⟨51054, by decide⟩,⟨51055, by decide⟩,⟨51056, by decide⟩,⟨51057, by decide⟩,⟨51058, by decide⟩]
def part2 : List (Fin 77381) := [⟨51059, by decide⟩,⟨51060, by decide⟩,⟨51061, by decide⟩,⟨51062, by decide⟩,⟨51063, by decide⟩,⟨51064, by decide⟩,⟨51065, by decide⟩,⟨51066, by decide⟩,⟨51067, by decide⟩,⟨51068, by decide⟩,⟨51069, by decide⟩,⟨51070, by decide⟩,⟨51071, by decide⟩,⟨51072, by decide⟩,⟨51073, by decide⟩,⟨51074, by decide⟩]
def part3 : List (Fin 77381) := [⟨51075, by decide⟩,⟨51076, by decide⟩,⟨51077, by decide⟩,⟨51078, by decide⟩,⟨51079, by decide⟩,⟨51080, by decide⟩,⟨51081, by decide⟩,⟨51082, by decide⟩,⟨51083, by decide⟩,⟨51084, by decide⟩,⟨51085, by decide⟩,⟨51086, by decide⟩,⟨51087, by decide⟩,⟨51088, by decide⟩,⟨51089, by decide⟩,⟨51090, by decide⟩]
def part4 : List (Fin 77381) := [⟨51091, by decide⟩,⟨51092, by decide⟩,⟨51093, by decide⟩,⟨51094, by decide⟩,⟨51095, by decide⟩,⟨51096, by decide⟩,⟨51097, by decide⟩,⟨51098, by decide⟩,⟨51099, by decide⟩,⟨51100, by decide⟩,⟨51101, by decide⟩,⟨51102, by decide⟩,⟨51103, by decide⟩,⟨51104, by decide⟩,⟨51105, by decide⟩,⟨51106, by decide⟩]
def part5 : List (Fin 77381) := [⟨51107, by decide⟩,⟨51108, by decide⟩,⟨51109, by decide⟩,⟨51110, by decide⟩,⟨51111, by decide⟩,⟨51112, by decide⟩,⟨51113, by decide⟩,⟨51114, by decide⟩,⟨51115, by decide⟩,⟨51116, by decide⟩,⟨51117, by decide⟩,⟨51118, by decide⟩,⟨51119, by decide⟩,⟨51120, by decide⟩,⟨51121, by decide⟩,⟨51122, by decide⟩]
def part6 : List (Fin 77381) := [⟨51123, by decide⟩,⟨51124, by decide⟩,⟨51125, by decide⟩,⟨51126, by decide⟩,⟨51127, by decide⟩,⟨51128, by decide⟩,⟨51129, by decide⟩,⟨51130, by decide⟩,⟨51131, by decide⟩,⟨51132, by decide⟩,⟨51133, by decide⟩,⟨51134, by decide⟩,⟨51135, by decide⟩,⟨51136, by decide⟩,⟨51137, by decide⟩,⟨51138, by decide⟩]
def part7 : List (Fin 77381) := [⟨51139, by decide⟩,⟨51140, by decide⟩,⟨51141, by decide⟩,⟨51142, by decide⟩,⟨51143, by decide⟩,⟨51144, by decide⟩,⟨51145, by decide⟩,⟨51146, by decide⟩,⟨51147, by decide⟩,⟨51148, by decide⟩,⟨51149, by decide⟩,⟨51150, by decide⟩,⟨51151, by decide⟩,⟨51152, by decide⟩,⟨51153, by decide⟩,⟨51154, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51027 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51027 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51027
