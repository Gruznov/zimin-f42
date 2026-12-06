import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64067`: IDs 64067 … 64194

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64067 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64067
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64067, by decide⟩,⟨64068, by decide⟩,⟨64069, by decide⟩,⟨64070, by decide⟩,⟨64071, by decide⟩,⟨64072, by decide⟩,⟨64073, by decide⟩,⟨64074, by decide⟩,⟨64075, by decide⟩,⟨64076, by decide⟩,⟨64077, by decide⟩,⟨64078, by decide⟩,⟨64079, by decide⟩,⟨64080, by decide⟩,⟨64081, by decide⟩,⟨64082, by decide⟩]
def part1 : List (Fin 77381) := [⟨64083, by decide⟩,⟨64084, by decide⟩,⟨64085, by decide⟩,⟨64086, by decide⟩,⟨64087, by decide⟩,⟨64088, by decide⟩,⟨64089, by decide⟩,⟨64090, by decide⟩,⟨64091, by decide⟩,⟨64092, by decide⟩,⟨64093, by decide⟩,⟨64094, by decide⟩,⟨64095, by decide⟩,⟨64096, by decide⟩,⟨64097, by decide⟩,⟨64098, by decide⟩]
def part2 : List (Fin 77381) := [⟨64099, by decide⟩,⟨64100, by decide⟩,⟨64101, by decide⟩,⟨64102, by decide⟩,⟨64103, by decide⟩,⟨64104, by decide⟩,⟨64105, by decide⟩,⟨64106, by decide⟩,⟨64107, by decide⟩,⟨64108, by decide⟩,⟨64109, by decide⟩,⟨64110, by decide⟩,⟨64111, by decide⟩,⟨64112, by decide⟩,⟨64113, by decide⟩,⟨64114, by decide⟩]
def part3 : List (Fin 77381) := [⟨64115, by decide⟩,⟨64116, by decide⟩,⟨64117, by decide⟩,⟨64118, by decide⟩,⟨64119, by decide⟩,⟨64120, by decide⟩,⟨64121, by decide⟩,⟨64122, by decide⟩,⟨64123, by decide⟩,⟨64124, by decide⟩,⟨64125, by decide⟩,⟨64126, by decide⟩,⟨64127, by decide⟩,⟨64128, by decide⟩,⟨64129, by decide⟩,⟨64130, by decide⟩]
def part4 : List (Fin 77381) := [⟨64131, by decide⟩,⟨64132, by decide⟩,⟨64133, by decide⟩,⟨64134, by decide⟩,⟨64135, by decide⟩,⟨64136, by decide⟩,⟨64137, by decide⟩,⟨64138, by decide⟩,⟨64139, by decide⟩,⟨64140, by decide⟩,⟨64141, by decide⟩,⟨64142, by decide⟩,⟨64143, by decide⟩,⟨64144, by decide⟩,⟨64145, by decide⟩,⟨64146, by decide⟩]
def part5 : List (Fin 77381) := [⟨64147, by decide⟩,⟨64148, by decide⟩,⟨64149, by decide⟩,⟨64150, by decide⟩,⟨64151, by decide⟩,⟨64152, by decide⟩,⟨64153, by decide⟩,⟨64154, by decide⟩,⟨64155, by decide⟩,⟨64156, by decide⟩,⟨64157, by decide⟩,⟨64158, by decide⟩,⟨64159, by decide⟩,⟨64160, by decide⟩,⟨64161, by decide⟩,⟨64162, by decide⟩]
def part6 : List (Fin 77381) := [⟨64163, by decide⟩,⟨64164, by decide⟩,⟨64165, by decide⟩,⟨64166, by decide⟩,⟨64167, by decide⟩,⟨64168, by decide⟩,⟨64169, by decide⟩,⟨64170, by decide⟩,⟨64171, by decide⟩,⟨64172, by decide⟩,⟨64173, by decide⟩,⟨64174, by decide⟩,⟨64175, by decide⟩,⟨64176, by decide⟩,⟨64177, by decide⟩,⟨64178, by decide⟩]
def part7 : List (Fin 77381) := [⟨64179, by decide⟩,⟨64180, by decide⟩,⟨64181, by decide⟩,⟨64182, by decide⟩,⟨64183, by decide⟩,⟨64184, by decide⟩,⟨64185, by decide⟩,⟨64186, by decide⟩,⟨64187, by decide⟩,⟨64188, by decide⟩,⟨64189, by decide⟩,⟨64190, by decide⟩,⟨64191, by decide⟩,⟨64192, by decide⟩,⟨64193, by decide⟩,⟨64194, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64067 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64067 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64067
