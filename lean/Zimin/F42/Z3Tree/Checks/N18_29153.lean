import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29153`: IDs 29153 … 29280

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29153 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29153
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29153, by decide⟩,⟨29154, by decide⟩,⟨29155, by decide⟩,⟨29156, by decide⟩,⟨29157, by decide⟩,⟨29158, by decide⟩,⟨29159, by decide⟩,⟨29160, by decide⟩,⟨29161, by decide⟩,⟨29162, by decide⟩,⟨29163, by decide⟩,⟨29164, by decide⟩,⟨29165, by decide⟩,⟨29166, by decide⟩,⟨29167, by decide⟩,⟨29168, by decide⟩]
def part1 : List (Fin 77381) := [⟨29169, by decide⟩,⟨29170, by decide⟩,⟨29171, by decide⟩,⟨29172, by decide⟩,⟨29173, by decide⟩,⟨29174, by decide⟩,⟨29175, by decide⟩,⟨29176, by decide⟩,⟨29177, by decide⟩,⟨29178, by decide⟩,⟨29179, by decide⟩,⟨29180, by decide⟩,⟨29181, by decide⟩,⟨29182, by decide⟩,⟨29183, by decide⟩,⟨29184, by decide⟩]
def part2 : List (Fin 77381) := [⟨29185, by decide⟩,⟨29186, by decide⟩,⟨29187, by decide⟩,⟨29188, by decide⟩,⟨29189, by decide⟩,⟨29190, by decide⟩,⟨29191, by decide⟩,⟨29192, by decide⟩,⟨29193, by decide⟩,⟨29194, by decide⟩,⟨29195, by decide⟩,⟨29196, by decide⟩,⟨29197, by decide⟩,⟨29198, by decide⟩,⟨29199, by decide⟩,⟨29200, by decide⟩]
def part3 : List (Fin 77381) := [⟨29201, by decide⟩,⟨29202, by decide⟩,⟨29203, by decide⟩,⟨29204, by decide⟩,⟨29205, by decide⟩,⟨29206, by decide⟩,⟨29207, by decide⟩,⟨29208, by decide⟩,⟨29209, by decide⟩,⟨29210, by decide⟩,⟨29211, by decide⟩,⟨29212, by decide⟩,⟨29213, by decide⟩,⟨29214, by decide⟩,⟨29215, by decide⟩,⟨29216, by decide⟩]
def part4 : List (Fin 77381) := [⟨29217, by decide⟩,⟨29218, by decide⟩,⟨29219, by decide⟩,⟨29220, by decide⟩,⟨29221, by decide⟩,⟨29222, by decide⟩,⟨29223, by decide⟩,⟨29224, by decide⟩,⟨29225, by decide⟩,⟨29226, by decide⟩,⟨29227, by decide⟩,⟨29228, by decide⟩,⟨29229, by decide⟩,⟨29230, by decide⟩,⟨29231, by decide⟩,⟨29232, by decide⟩]
def part5 : List (Fin 77381) := [⟨29233, by decide⟩,⟨29234, by decide⟩,⟨29235, by decide⟩,⟨29236, by decide⟩,⟨29237, by decide⟩,⟨29238, by decide⟩,⟨29239, by decide⟩,⟨29240, by decide⟩,⟨29241, by decide⟩,⟨29242, by decide⟩,⟨29243, by decide⟩,⟨29244, by decide⟩,⟨29245, by decide⟩,⟨29246, by decide⟩,⟨29247, by decide⟩,⟨29248, by decide⟩]
def part6 : List (Fin 77381) := [⟨29249, by decide⟩,⟨29250, by decide⟩,⟨29251, by decide⟩,⟨29252, by decide⟩,⟨29253, by decide⟩,⟨29254, by decide⟩,⟨29255, by decide⟩,⟨29256, by decide⟩,⟨29257, by decide⟩,⟨29258, by decide⟩,⟨29259, by decide⟩,⟨29260, by decide⟩,⟨29261, by decide⟩,⟨29262, by decide⟩,⟨29263, by decide⟩,⟨29264, by decide⟩]
def part7 : List (Fin 77381) := [⟨29265, by decide⟩,⟨29266, by decide⟩,⟨29267, by decide⟩,⟨29268, by decide⟩,⟨29269, by decide⟩,⟨29270, by decide⟩,⟨29271, by decide⟩,⟨29272, by decide⟩,⟨29273, by decide⟩,⟨29274, by decide⟩,⟨29275, by decide⟩,⟨29276, by decide⟩,⟨29277, by decide⟩,⟨29278, by decide⟩,⟨29279, by decide⟩,⟨29280, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29153 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29153 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29153
