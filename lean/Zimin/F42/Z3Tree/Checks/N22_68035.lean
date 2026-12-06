import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_68035`: IDs 68035 … 68162

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68035 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_68035
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68035, by decide⟩,⟨68036, by decide⟩,⟨68037, by decide⟩,⟨68038, by decide⟩,⟨68039, by decide⟩,⟨68040, by decide⟩,⟨68041, by decide⟩,⟨68042, by decide⟩,⟨68043, by decide⟩,⟨68044, by decide⟩,⟨68045, by decide⟩,⟨68046, by decide⟩,⟨68047, by decide⟩,⟨68048, by decide⟩,⟨68049, by decide⟩,⟨68050, by decide⟩]
def part1 : List (Fin 77381) := [⟨68051, by decide⟩,⟨68052, by decide⟩,⟨68053, by decide⟩,⟨68054, by decide⟩,⟨68055, by decide⟩,⟨68056, by decide⟩,⟨68057, by decide⟩,⟨68058, by decide⟩,⟨68059, by decide⟩,⟨68060, by decide⟩,⟨68061, by decide⟩,⟨68062, by decide⟩,⟨68063, by decide⟩,⟨68064, by decide⟩,⟨68065, by decide⟩,⟨68066, by decide⟩]
def part2 : List (Fin 77381) := [⟨68067, by decide⟩,⟨68068, by decide⟩,⟨68069, by decide⟩,⟨68070, by decide⟩,⟨68071, by decide⟩,⟨68072, by decide⟩,⟨68073, by decide⟩,⟨68074, by decide⟩,⟨68075, by decide⟩,⟨68076, by decide⟩,⟨68077, by decide⟩,⟨68078, by decide⟩,⟨68079, by decide⟩,⟨68080, by decide⟩,⟨68081, by decide⟩,⟨68082, by decide⟩]
def part3 : List (Fin 77381) := [⟨68083, by decide⟩,⟨68084, by decide⟩,⟨68085, by decide⟩,⟨68086, by decide⟩,⟨68087, by decide⟩,⟨68088, by decide⟩,⟨68089, by decide⟩,⟨68090, by decide⟩,⟨68091, by decide⟩,⟨68092, by decide⟩,⟨68093, by decide⟩,⟨68094, by decide⟩,⟨68095, by decide⟩,⟨68096, by decide⟩,⟨68097, by decide⟩,⟨68098, by decide⟩]
def part4 : List (Fin 77381) := [⟨68099, by decide⟩,⟨68100, by decide⟩,⟨68101, by decide⟩,⟨68102, by decide⟩,⟨68103, by decide⟩,⟨68104, by decide⟩,⟨68105, by decide⟩,⟨68106, by decide⟩,⟨68107, by decide⟩,⟨68108, by decide⟩,⟨68109, by decide⟩,⟨68110, by decide⟩,⟨68111, by decide⟩,⟨68112, by decide⟩,⟨68113, by decide⟩,⟨68114, by decide⟩]
def part5 : List (Fin 77381) := [⟨68115, by decide⟩,⟨68116, by decide⟩,⟨68117, by decide⟩,⟨68118, by decide⟩,⟨68119, by decide⟩,⟨68120, by decide⟩,⟨68121, by decide⟩,⟨68122, by decide⟩,⟨68123, by decide⟩,⟨68124, by decide⟩,⟨68125, by decide⟩,⟨68126, by decide⟩,⟨68127, by decide⟩,⟨68128, by decide⟩,⟨68129, by decide⟩,⟨68130, by decide⟩]
def part6 : List (Fin 77381) := [⟨68131, by decide⟩,⟨68132, by decide⟩,⟨68133, by decide⟩,⟨68134, by decide⟩,⟨68135, by decide⟩,⟨68136, by decide⟩,⟨68137, by decide⟩,⟨68138, by decide⟩,⟨68139, by decide⟩,⟨68140, by decide⟩,⟨68141, by decide⟩,⟨68142, by decide⟩,⟨68143, by decide⟩,⟨68144, by decide⟩,⟨68145, by decide⟩,⟨68146, by decide⟩]
def part7 : List (Fin 77381) := [⟨68147, by decide⟩,⟨68148, by decide⟩,⟨68149, by decide⟩,⟨68150, by decide⟩,⟨68151, by decide⟩,⟨68152, by decide⟩,⟨68153, by decide⟩,⟨68154, by decide⟩,⟨68155, by decide⟩,⟨68156, by decide⟩,⟨68157, by decide⟩,⟨68158, by decide⟩,⟨68159, by decide⟩,⟨68160, by decide⟩,⟨68161, by decide⟩,⟨68162, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68035 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68035 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_68035
