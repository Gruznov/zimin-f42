import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45091`: IDs 45091 … 45218

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45091 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45091
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45091, by decide⟩,⟨45092, by decide⟩,⟨45093, by decide⟩,⟨45094, by decide⟩,⟨45095, by decide⟩,⟨45096, by decide⟩,⟨45097, by decide⟩,⟨45098, by decide⟩,⟨45099, by decide⟩,⟨45100, by decide⟩,⟨45101, by decide⟩,⟨45102, by decide⟩,⟨45103, by decide⟩,⟨45104, by decide⟩,⟨45105, by decide⟩,⟨45106, by decide⟩]
def part1 : List (Fin 77381) := [⟨45107, by decide⟩,⟨45108, by decide⟩,⟨45109, by decide⟩,⟨45110, by decide⟩,⟨45111, by decide⟩,⟨45112, by decide⟩,⟨45113, by decide⟩,⟨45114, by decide⟩,⟨45115, by decide⟩,⟨45116, by decide⟩,⟨45117, by decide⟩,⟨45118, by decide⟩,⟨45119, by decide⟩,⟨45120, by decide⟩,⟨45121, by decide⟩,⟨45122, by decide⟩]
def part2 : List (Fin 77381) := [⟨45123, by decide⟩,⟨45124, by decide⟩,⟨45125, by decide⟩,⟨45126, by decide⟩,⟨45127, by decide⟩,⟨45128, by decide⟩,⟨45129, by decide⟩,⟨45130, by decide⟩,⟨45131, by decide⟩,⟨45132, by decide⟩,⟨45133, by decide⟩,⟨45134, by decide⟩,⟨45135, by decide⟩,⟨45136, by decide⟩,⟨45137, by decide⟩,⟨45138, by decide⟩]
def part3 : List (Fin 77381) := [⟨45139, by decide⟩,⟨45140, by decide⟩,⟨45141, by decide⟩,⟨45142, by decide⟩,⟨45143, by decide⟩,⟨45144, by decide⟩,⟨45145, by decide⟩,⟨45146, by decide⟩,⟨45147, by decide⟩,⟨45148, by decide⟩,⟨45149, by decide⟩,⟨45150, by decide⟩,⟨45151, by decide⟩,⟨45152, by decide⟩,⟨45153, by decide⟩,⟨45154, by decide⟩]
def part4 : List (Fin 77381) := [⟨45155, by decide⟩,⟨45156, by decide⟩,⟨45157, by decide⟩,⟨45158, by decide⟩,⟨45159, by decide⟩,⟨45160, by decide⟩,⟨45161, by decide⟩,⟨45162, by decide⟩,⟨45163, by decide⟩,⟨45164, by decide⟩,⟨45165, by decide⟩,⟨45166, by decide⟩,⟨45167, by decide⟩,⟨45168, by decide⟩,⟨45169, by decide⟩,⟨45170, by decide⟩]
def part5 : List (Fin 77381) := [⟨45171, by decide⟩,⟨45172, by decide⟩,⟨45173, by decide⟩,⟨45174, by decide⟩,⟨45175, by decide⟩,⟨45176, by decide⟩,⟨45177, by decide⟩,⟨45178, by decide⟩,⟨45179, by decide⟩,⟨45180, by decide⟩,⟨45181, by decide⟩,⟨45182, by decide⟩,⟨45183, by decide⟩,⟨45184, by decide⟩,⟨45185, by decide⟩,⟨45186, by decide⟩]
def part6 : List (Fin 77381) := [⟨45187, by decide⟩,⟨45188, by decide⟩,⟨45189, by decide⟩,⟨45190, by decide⟩,⟨45191, by decide⟩,⟨45192, by decide⟩,⟨45193, by decide⟩,⟨45194, by decide⟩,⟨45195, by decide⟩,⟨45196, by decide⟩,⟨45197, by decide⟩,⟨45198, by decide⟩,⟨45199, by decide⟩,⟨45200, by decide⟩,⟨45201, by decide⟩,⟨45202, by decide⟩]
def part7 : List (Fin 77381) := [⟨45203, by decide⟩,⟨45204, by decide⟩,⟨45205, by decide⟩,⟨45206, by decide⟩,⟨45207, by decide⟩,⟨45208, by decide⟩,⟨45209, by decide⟩,⟨45210, by decide⟩,⟨45211, by decide⟩,⟨45212, by decide⟩,⟨45213, by decide⟩,⟨45214, by decide⟩,⟨45215, by decide⟩,⟨45216, by decide⟩,⟨45217, by decide⟩,⟨45218, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45091 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45091 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45091
