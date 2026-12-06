import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66115`: IDs 66115 … 66242

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66115 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66115
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66115, by decide⟩,⟨66116, by decide⟩,⟨66117, by decide⟩,⟨66118, by decide⟩,⟨66119, by decide⟩,⟨66120, by decide⟩,⟨66121, by decide⟩,⟨66122, by decide⟩,⟨66123, by decide⟩,⟨66124, by decide⟩,⟨66125, by decide⟩,⟨66126, by decide⟩,⟨66127, by decide⟩,⟨66128, by decide⟩,⟨66129, by decide⟩,⟨66130, by decide⟩]
def part1 : List (Fin 77381) := [⟨66131, by decide⟩,⟨66132, by decide⟩,⟨66133, by decide⟩,⟨66134, by decide⟩,⟨66135, by decide⟩,⟨66136, by decide⟩,⟨66137, by decide⟩,⟨66138, by decide⟩,⟨66139, by decide⟩,⟨66140, by decide⟩,⟨66141, by decide⟩,⟨66142, by decide⟩,⟨66143, by decide⟩,⟨66144, by decide⟩,⟨66145, by decide⟩,⟨66146, by decide⟩]
def part2 : List (Fin 77381) := [⟨66147, by decide⟩,⟨66148, by decide⟩,⟨66149, by decide⟩,⟨66150, by decide⟩,⟨66151, by decide⟩,⟨66152, by decide⟩,⟨66153, by decide⟩,⟨66154, by decide⟩,⟨66155, by decide⟩,⟨66156, by decide⟩,⟨66157, by decide⟩,⟨66158, by decide⟩,⟨66159, by decide⟩,⟨66160, by decide⟩,⟨66161, by decide⟩,⟨66162, by decide⟩]
def part3 : List (Fin 77381) := [⟨66163, by decide⟩,⟨66164, by decide⟩,⟨66165, by decide⟩,⟨66166, by decide⟩,⟨66167, by decide⟩,⟨66168, by decide⟩,⟨66169, by decide⟩,⟨66170, by decide⟩,⟨66171, by decide⟩,⟨66172, by decide⟩,⟨66173, by decide⟩,⟨66174, by decide⟩,⟨66175, by decide⟩,⟨66176, by decide⟩,⟨66177, by decide⟩,⟨66178, by decide⟩]
def part4 : List (Fin 77381) := [⟨66179, by decide⟩,⟨66180, by decide⟩,⟨66181, by decide⟩,⟨66182, by decide⟩,⟨66183, by decide⟩,⟨66184, by decide⟩,⟨66185, by decide⟩,⟨66186, by decide⟩,⟨66187, by decide⟩,⟨66188, by decide⟩,⟨66189, by decide⟩,⟨66190, by decide⟩,⟨66191, by decide⟩,⟨66192, by decide⟩,⟨66193, by decide⟩,⟨66194, by decide⟩]
def part5 : List (Fin 77381) := [⟨66195, by decide⟩,⟨66196, by decide⟩,⟨66197, by decide⟩,⟨66198, by decide⟩,⟨66199, by decide⟩,⟨66200, by decide⟩,⟨66201, by decide⟩,⟨66202, by decide⟩,⟨66203, by decide⟩,⟨66204, by decide⟩,⟨66205, by decide⟩,⟨66206, by decide⟩,⟨66207, by decide⟩,⟨66208, by decide⟩,⟨66209, by decide⟩,⟨66210, by decide⟩]
def part6 : List (Fin 77381) := [⟨66211, by decide⟩,⟨66212, by decide⟩,⟨66213, by decide⟩,⟨66214, by decide⟩,⟨66215, by decide⟩,⟨66216, by decide⟩,⟨66217, by decide⟩,⟨66218, by decide⟩,⟨66219, by decide⟩,⟨66220, by decide⟩,⟨66221, by decide⟩,⟨66222, by decide⟩,⟨66223, by decide⟩,⟨66224, by decide⟩,⟨66225, by decide⟩,⟨66226, by decide⟩]
def part7 : List (Fin 77381) := [⟨66227, by decide⟩,⟨66228, by decide⟩,⟨66229, by decide⟩,⟨66230, by decide⟩,⟨66231, by decide⟩,⟨66232, by decide⟩,⟨66233, by decide⟩,⟨66234, by decide⟩,⟨66235, by decide⟩,⟨66236, by decide⟩,⟨66237, by decide⟩,⟨66238, by decide⟩,⟨66239, by decide⟩,⟨66240, by decide⟩,⟨66241, by decide⟩,⟨66242, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66115 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66115 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66115
