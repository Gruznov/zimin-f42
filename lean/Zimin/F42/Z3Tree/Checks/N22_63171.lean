import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63171`: IDs 63171 … 63298

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63171 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63171
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63171, by decide⟩,⟨63172, by decide⟩,⟨63173, by decide⟩,⟨63174, by decide⟩,⟨63175, by decide⟩,⟨63176, by decide⟩,⟨63177, by decide⟩,⟨63178, by decide⟩,⟨63179, by decide⟩,⟨63180, by decide⟩,⟨63181, by decide⟩,⟨63182, by decide⟩,⟨63183, by decide⟩,⟨63184, by decide⟩,⟨63185, by decide⟩,⟨63186, by decide⟩]
def part1 : List (Fin 77381) := [⟨63187, by decide⟩,⟨63188, by decide⟩,⟨63189, by decide⟩,⟨63190, by decide⟩,⟨63191, by decide⟩,⟨63192, by decide⟩,⟨63193, by decide⟩,⟨63194, by decide⟩,⟨63195, by decide⟩,⟨63196, by decide⟩,⟨63197, by decide⟩,⟨63198, by decide⟩,⟨63199, by decide⟩,⟨63200, by decide⟩,⟨63201, by decide⟩,⟨63202, by decide⟩]
def part2 : List (Fin 77381) := [⟨63203, by decide⟩,⟨63204, by decide⟩,⟨63205, by decide⟩,⟨63206, by decide⟩,⟨63207, by decide⟩,⟨63208, by decide⟩,⟨63209, by decide⟩,⟨63210, by decide⟩,⟨63211, by decide⟩,⟨63212, by decide⟩,⟨63213, by decide⟩,⟨63214, by decide⟩,⟨63215, by decide⟩,⟨63216, by decide⟩,⟨63217, by decide⟩,⟨63218, by decide⟩]
def part3 : List (Fin 77381) := [⟨63219, by decide⟩,⟨63220, by decide⟩,⟨63221, by decide⟩,⟨63222, by decide⟩,⟨63223, by decide⟩,⟨63224, by decide⟩,⟨63225, by decide⟩,⟨63226, by decide⟩,⟨63227, by decide⟩,⟨63228, by decide⟩,⟨63229, by decide⟩,⟨63230, by decide⟩,⟨63231, by decide⟩,⟨63232, by decide⟩,⟨63233, by decide⟩,⟨63234, by decide⟩]
def part4 : List (Fin 77381) := [⟨63235, by decide⟩,⟨63236, by decide⟩,⟨63237, by decide⟩,⟨63238, by decide⟩,⟨63239, by decide⟩,⟨63240, by decide⟩,⟨63241, by decide⟩,⟨63242, by decide⟩,⟨63243, by decide⟩,⟨63244, by decide⟩,⟨63245, by decide⟩,⟨63246, by decide⟩,⟨63247, by decide⟩,⟨63248, by decide⟩,⟨63249, by decide⟩,⟨63250, by decide⟩]
def part5 : List (Fin 77381) := [⟨63251, by decide⟩,⟨63252, by decide⟩,⟨63253, by decide⟩,⟨63254, by decide⟩,⟨63255, by decide⟩,⟨63256, by decide⟩,⟨63257, by decide⟩,⟨63258, by decide⟩,⟨63259, by decide⟩,⟨63260, by decide⟩,⟨63261, by decide⟩,⟨63262, by decide⟩,⟨63263, by decide⟩,⟨63264, by decide⟩,⟨63265, by decide⟩,⟨63266, by decide⟩]
def part6 : List (Fin 77381) := [⟨63267, by decide⟩,⟨63268, by decide⟩,⟨63269, by decide⟩,⟨63270, by decide⟩,⟨63271, by decide⟩,⟨63272, by decide⟩,⟨63273, by decide⟩,⟨63274, by decide⟩,⟨63275, by decide⟩,⟨63276, by decide⟩,⟨63277, by decide⟩,⟨63278, by decide⟩,⟨63279, by decide⟩,⟨63280, by decide⟩,⟨63281, by decide⟩,⟨63282, by decide⟩]
def part7 : List (Fin 77381) := [⟨63283, by decide⟩,⟨63284, by decide⟩,⟨63285, by decide⟩,⟨63286, by decide⟩,⟨63287, by decide⟩,⟨63288, by decide⟩,⟨63289, by decide⟩,⟨63290, by decide⟩,⟨63291, by decide⟩,⟨63292, by decide⟩,⟨63293, by decide⟩,⟨63294, by decide⟩,⟨63295, by decide⟩,⟨63296, by decide⟩,⟨63297, by decide⟩,⟨63298, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63171 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63171 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63171
