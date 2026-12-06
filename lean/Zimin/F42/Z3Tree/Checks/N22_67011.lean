import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67011`: IDs 67011 … 67138

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67011 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67011
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67011, by decide⟩,⟨67012, by decide⟩,⟨67013, by decide⟩,⟨67014, by decide⟩,⟨67015, by decide⟩,⟨67016, by decide⟩,⟨67017, by decide⟩,⟨67018, by decide⟩,⟨67019, by decide⟩,⟨67020, by decide⟩,⟨67021, by decide⟩,⟨67022, by decide⟩,⟨67023, by decide⟩,⟨67024, by decide⟩,⟨67025, by decide⟩,⟨67026, by decide⟩]
def part1 : List (Fin 77381) := [⟨67027, by decide⟩,⟨67028, by decide⟩,⟨67029, by decide⟩,⟨67030, by decide⟩,⟨67031, by decide⟩,⟨67032, by decide⟩,⟨67033, by decide⟩,⟨67034, by decide⟩,⟨67035, by decide⟩,⟨67036, by decide⟩,⟨67037, by decide⟩,⟨67038, by decide⟩,⟨67039, by decide⟩,⟨67040, by decide⟩,⟨67041, by decide⟩,⟨67042, by decide⟩]
def part2 : List (Fin 77381) := [⟨67043, by decide⟩,⟨67044, by decide⟩,⟨67045, by decide⟩,⟨67046, by decide⟩,⟨67047, by decide⟩,⟨67048, by decide⟩,⟨67049, by decide⟩,⟨67050, by decide⟩,⟨67051, by decide⟩,⟨67052, by decide⟩,⟨67053, by decide⟩,⟨67054, by decide⟩,⟨67055, by decide⟩,⟨67056, by decide⟩,⟨67057, by decide⟩,⟨67058, by decide⟩]
def part3 : List (Fin 77381) := [⟨67059, by decide⟩,⟨67060, by decide⟩,⟨67061, by decide⟩,⟨67062, by decide⟩,⟨67063, by decide⟩,⟨67064, by decide⟩,⟨67065, by decide⟩,⟨67066, by decide⟩,⟨67067, by decide⟩,⟨67068, by decide⟩,⟨67069, by decide⟩,⟨67070, by decide⟩,⟨67071, by decide⟩,⟨67072, by decide⟩,⟨67073, by decide⟩,⟨67074, by decide⟩]
def part4 : List (Fin 77381) := [⟨67075, by decide⟩,⟨67076, by decide⟩,⟨67077, by decide⟩,⟨67078, by decide⟩,⟨67079, by decide⟩,⟨67080, by decide⟩,⟨67081, by decide⟩,⟨67082, by decide⟩,⟨67083, by decide⟩,⟨67084, by decide⟩,⟨67085, by decide⟩,⟨67086, by decide⟩,⟨67087, by decide⟩,⟨67088, by decide⟩,⟨67089, by decide⟩,⟨67090, by decide⟩]
def part5 : List (Fin 77381) := [⟨67091, by decide⟩,⟨67092, by decide⟩,⟨67093, by decide⟩,⟨67094, by decide⟩,⟨67095, by decide⟩,⟨67096, by decide⟩,⟨67097, by decide⟩,⟨67098, by decide⟩,⟨67099, by decide⟩,⟨67100, by decide⟩,⟨67101, by decide⟩,⟨67102, by decide⟩,⟨67103, by decide⟩,⟨67104, by decide⟩,⟨67105, by decide⟩,⟨67106, by decide⟩]
def part6 : List (Fin 77381) := [⟨67107, by decide⟩,⟨67108, by decide⟩,⟨67109, by decide⟩,⟨67110, by decide⟩,⟨67111, by decide⟩,⟨67112, by decide⟩,⟨67113, by decide⟩,⟨67114, by decide⟩,⟨67115, by decide⟩,⟨67116, by decide⟩,⟨67117, by decide⟩,⟨67118, by decide⟩,⟨67119, by decide⟩,⟨67120, by decide⟩,⟨67121, by decide⟩,⟨67122, by decide⟩]
def part7 : List (Fin 77381) := [⟨67123, by decide⟩,⟨67124, by decide⟩,⟨67125, by decide⟩,⟨67126, by decide⟩,⟨67127, by decide⟩,⟨67128, by decide⟩,⟨67129, by decide⟩,⟨67130, by decide⟩,⟨67131, by decide⟩,⟨67132, by decide⟩,⟨67133, by decide⟩,⟨67134, by decide⟩,⟨67135, by decide⟩,⟨67136, by decide⟩,⟨67137, by decide⟩,⟨67138, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67011 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67011 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67011
