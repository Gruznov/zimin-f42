import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65987`: IDs 65987 … 66114

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65987 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65987
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65987, by decide⟩,⟨65988, by decide⟩,⟨65989, by decide⟩,⟨65990, by decide⟩,⟨65991, by decide⟩,⟨65992, by decide⟩,⟨65993, by decide⟩,⟨65994, by decide⟩,⟨65995, by decide⟩,⟨65996, by decide⟩,⟨65997, by decide⟩,⟨65998, by decide⟩,⟨65999, by decide⟩,⟨66000, by decide⟩,⟨66001, by decide⟩,⟨66002, by decide⟩]
def part1 : List (Fin 77381) := [⟨66003, by decide⟩,⟨66004, by decide⟩,⟨66005, by decide⟩,⟨66006, by decide⟩,⟨66007, by decide⟩,⟨66008, by decide⟩,⟨66009, by decide⟩,⟨66010, by decide⟩,⟨66011, by decide⟩,⟨66012, by decide⟩,⟨66013, by decide⟩,⟨66014, by decide⟩,⟨66015, by decide⟩,⟨66016, by decide⟩,⟨66017, by decide⟩,⟨66018, by decide⟩]
def part2 : List (Fin 77381) := [⟨66019, by decide⟩,⟨66020, by decide⟩,⟨66021, by decide⟩,⟨66022, by decide⟩,⟨66023, by decide⟩,⟨66024, by decide⟩,⟨66025, by decide⟩,⟨66026, by decide⟩,⟨66027, by decide⟩,⟨66028, by decide⟩,⟨66029, by decide⟩,⟨66030, by decide⟩,⟨66031, by decide⟩,⟨66032, by decide⟩,⟨66033, by decide⟩,⟨66034, by decide⟩]
def part3 : List (Fin 77381) := [⟨66035, by decide⟩,⟨66036, by decide⟩,⟨66037, by decide⟩,⟨66038, by decide⟩,⟨66039, by decide⟩,⟨66040, by decide⟩,⟨66041, by decide⟩,⟨66042, by decide⟩,⟨66043, by decide⟩,⟨66044, by decide⟩,⟨66045, by decide⟩,⟨66046, by decide⟩,⟨66047, by decide⟩,⟨66048, by decide⟩,⟨66049, by decide⟩,⟨66050, by decide⟩]
def part4 : List (Fin 77381) := [⟨66051, by decide⟩,⟨66052, by decide⟩,⟨66053, by decide⟩,⟨66054, by decide⟩,⟨66055, by decide⟩,⟨66056, by decide⟩,⟨66057, by decide⟩,⟨66058, by decide⟩,⟨66059, by decide⟩,⟨66060, by decide⟩,⟨66061, by decide⟩,⟨66062, by decide⟩,⟨66063, by decide⟩,⟨66064, by decide⟩,⟨66065, by decide⟩,⟨66066, by decide⟩]
def part5 : List (Fin 77381) := [⟨66067, by decide⟩,⟨66068, by decide⟩,⟨66069, by decide⟩,⟨66070, by decide⟩,⟨66071, by decide⟩,⟨66072, by decide⟩,⟨66073, by decide⟩,⟨66074, by decide⟩,⟨66075, by decide⟩,⟨66076, by decide⟩,⟨66077, by decide⟩,⟨66078, by decide⟩,⟨66079, by decide⟩,⟨66080, by decide⟩,⟨66081, by decide⟩,⟨66082, by decide⟩]
def part6 : List (Fin 77381) := [⟨66083, by decide⟩,⟨66084, by decide⟩,⟨66085, by decide⟩,⟨66086, by decide⟩,⟨66087, by decide⟩,⟨66088, by decide⟩,⟨66089, by decide⟩,⟨66090, by decide⟩,⟨66091, by decide⟩,⟨66092, by decide⟩,⟨66093, by decide⟩,⟨66094, by decide⟩,⟨66095, by decide⟩,⟨66096, by decide⟩,⟨66097, by decide⟩,⟨66098, by decide⟩]
def part7 : List (Fin 77381) := [⟨66099, by decide⟩,⟨66100, by decide⟩,⟨66101, by decide⟩,⟨66102, by decide⟩,⟨66103, by decide⟩,⟨66104, by decide⟩,⟨66105, by decide⟩,⟨66106, by decide⟩,⟨66107, by decide⟩,⟨66108, by decide⟩,⟨66109, by decide⟩,⟨66110, by decide⟩,⟨66111, by decide⟩,⟨66112, by decide⟩,⟨66113, by decide⟩,⟨66114, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65987 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65987 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65987
