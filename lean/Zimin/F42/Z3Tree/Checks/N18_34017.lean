import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34017`: IDs 34017 … 34144

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34017 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34017
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34017, by decide⟩,⟨34018, by decide⟩,⟨34019, by decide⟩,⟨34020, by decide⟩,⟨34021, by decide⟩,⟨34022, by decide⟩,⟨34023, by decide⟩,⟨34024, by decide⟩,⟨34025, by decide⟩,⟨34026, by decide⟩,⟨34027, by decide⟩,⟨34028, by decide⟩,⟨34029, by decide⟩,⟨34030, by decide⟩,⟨34031, by decide⟩,⟨34032, by decide⟩]
def part1 : List (Fin 77381) := [⟨34033, by decide⟩,⟨34034, by decide⟩,⟨34035, by decide⟩,⟨34036, by decide⟩,⟨34037, by decide⟩,⟨34038, by decide⟩,⟨34039, by decide⟩,⟨34040, by decide⟩,⟨34041, by decide⟩,⟨34042, by decide⟩,⟨34043, by decide⟩,⟨34044, by decide⟩,⟨34045, by decide⟩,⟨34046, by decide⟩,⟨34047, by decide⟩,⟨34048, by decide⟩]
def part2 : List (Fin 77381) := [⟨34049, by decide⟩,⟨34050, by decide⟩,⟨34051, by decide⟩,⟨34052, by decide⟩,⟨34053, by decide⟩,⟨34054, by decide⟩,⟨34055, by decide⟩,⟨34056, by decide⟩,⟨34057, by decide⟩,⟨34058, by decide⟩,⟨34059, by decide⟩,⟨34060, by decide⟩,⟨34061, by decide⟩,⟨34062, by decide⟩,⟨34063, by decide⟩,⟨34064, by decide⟩]
def part3 : List (Fin 77381) := [⟨34065, by decide⟩,⟨34066, by decide⟩,⟨34067, by decide⟩,⟨34068, by decide⟩,⟨34069, by decide⟩,⟨34070, by decide⟩,⟨34071, by decide⟩,⟨34072, by decide⟩,⟨34073, by decide⟩,⟨34074, by decide⟩,⟨34075, by decide⟩,⟨34076, by decide⟩,⟨34077, by decide⟩,⟨34078, by decide⟩,⟨34079, by decide⟩,⟨34080, by decide⟩]
def part4 : List (Fin 77381) := [⟨34081, by decide⟩,⟨34082, by decide⟩,⟨34083, by decide⟩,⟨34084, by decide⟩,⟨34085, by decide⟩,⟨34086, by decide⟩,⟨34087, by decide⟩,⟨34088, by decide⟩,⟨34089, by decide⟩,⟨34090, by decide⟩,⟨34091, by decide⟩,⟨34092, by decide⟩,⟨34093, by decide⟩,⟨34094, by decide⟩,⟨34095, by decide⟩,⟨34096, by decide⟩]
def part5 : List (Fin 77381) := [⟨34097, by decide⟩,⟨34098, by decide⟩,⟨34099, by decide⟩,⟨34100, by decide⟩,⟨34101, by decide⟩,⟨34102, by decide⟩,⟨34103, by decide⟩,⟨34104, by decide⟩,⟨34105, by decide⟩,⟨34106, by decide⟩,⟨34107, by decide⟩,⟨34108, by decide⟩,⟨34109, by decide⟩,⟨34110, by decide⟩,⟨34111, by decide⟩,⟨34112, by decide⟩]
def part6 : List (Fin 77381) := [⟨34113, by decide⟩,⟨34114, by decide⟩,⟨34115, by decide⟩,⟨34116, by decide⟩,⟨34117, by decide⟩,⟨34118, by decide⟩,⟨34119, by decide⟩,⟨34120, by decide⟩,⟨34121, by decide⟩,⟨34122, by decide⟩,⟨34123, by decide⟩,⟨34124, by decide⟩,⟨34125, by decide⟩,⟨34126, by decide⟩,⟨34127, by decide⟩,⟨34128, by decide⟩]
def part7 : List (Fin 77381) := [⟨34129, by decide⟩,⟨34130, by decide⟩,⟨34131, by decide⟩,⟨34132, by decide⟩,⟨34133, by decide⟩,⟨34134, by decide⟩,⟨34135, by decide⟩,⟨34136, by decide⟩,⟨34137, by decide⟩,⟨34138, by decide⟩,⟨34139, by decide⟩,⟨34140, by decide⟩,⟨34141, by decide⟩,⟨34142, by decide⟩,⟨34143, by decide⟩,⟨34144, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34017 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34017 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34017
