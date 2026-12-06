import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64195`: IDs 64195 … 64322

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64195 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64195
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64195, by decide⟩,⟨64196, by decide⟩,⟨64197, by decide⟩,⟨64198, by decide⟩,⟨64199, by decide⟩,⟨64200, by decide⟩,⟨64201, by decide⟩,⟨64202, by decide⟩,⟨64203, by decide⟩,⟨64204, by decide⟩,⟨64205, by decide⟩,⟨64206, by decide⟩,⟨64207, by decide⟩,⟨64208, by decide⟩,⟨64209, by decide⟩,⟨64210, by decide⟩]
def part1 : List (Fin 77381) := [⟨64211, by decide⟩,⟨64212, by decide⟩,⟨64213, by decide⟩,⟨64214, by decide⟩,⟨64215, by decide⟩,⟨64216, by decide⟩,⟨64217, by decide⟩,⟨64218, by decide⟩,⟨64219, by decide⟩,⟨64220, by decide⟩,⟨64221, by decide⟩,⟨64222, by decide⟩,⟨64223, by decide⟩,⟨64224, by decide⟩,⟨64225, by decide⟩,⟨64226, by decide⟩]
def part2 : List (Fin 77381) := [⟨64227, by decide⟩,⟨64228, by decide⟩,⟨64229, by decide⟩,⟨64230, by decide⟩,⟨64231, by decide⟩,⟨64232, by decide⟩,⟨64233, by decide⟩,⟨64234, by decide⟩,⟨64235, by decide⟩,⟨64236, by decide⟩,⟨64237, by decide⟩,⟨64238, by decide⟩,⟨64239, by decide⟩,⟨64240, by decide⟩,⟨64241, by decide⟩,⟨64242, by decide⟩]
def part3 : List (Fin 77381) := [⟨64243, by decide⟩,⟨64244, by decide⟩,⟨64245, by decide⟩,⟨64246, by decide⟩,⟨64247, by decide⟩,⟨64248, by decide⟩,⟨64249, by decide⟩,⟨64250, by decide⟩,⟨64251, by decide⟩,⟨64252, by decide⟩,⟨64253, by decide⟩,⟨64254, by decide⟩,⟨64255, by decide⟩,⟨64256, by decide⟩,⟨64257, by decide⟩,⟨64258, by decide⟩]
def part4 : List (Fin 77381) := [⟨64259, by decide⟩,⟨64260, by decide⟩,⟨64261, by decide⟩,⟨64262, by decide⟩,⟨64263, by decide⟩,⟨64264, by decide⟩,⟨64265, by decide⟩,⟨64266, by decide⟩,⟨64267, by decide⟩,⟨64268, by decide⟩,⟨64269, by decide⟩,⟨64270, by decide⟩,⟨64271, by decide⟩,⟨64272, by decide⟩,⟨64273, by decide⟩,⟨64274, by decide⟩]
def part5 : List (Fin 77381) := [⟨64275, by decide⟩,⟨64276, by decide⟩,⟨64277, by decide⟩,⟨64278, by decide⟩,⟨64279, by decide⟩,⟨64280, by decide⟩,⟨64281, by decide⟩,⟨64282, by decide⟩,⟨64283, by decide⟩,⟨64284, by decide⟩,⟨64285, by decide⟩,⟨64286, by decide⟩,⟨64287, by decide⟩,⟨64288, by decide⟩,⟨64289, by decide⟩,⟨64290, by decide⟩]
def part6 : List (Fin 77381) := [⟨64291, by decide⟩,⟨64292, by decide⟩,⟨64293, by decide⟩,⟨64294, by decide⟩,⟨64295, by decide⟩,⟨64296, by decide⟩,⟨64297, by decide⟩,⟨64298, by decide⟩,⟨64299, by decide⟩,⟨64300, by decide⟩,⟨64301, by decide⟩,⟨64302, by decide⟩,⟨64303, by decide⟩,⟨64304, by decide⟩,⟨64305, by decide⟩,⟨64306, by decide⟩]
def part7 : List (Fin 77381) := [⟨64307, by decide⟩,⟨64308, by decide⟩,⟨64309, by decide⟩,⟨64310, by decide⟩,⟨64311, by decide⟩,⟨64312, by decide⟩,⟨64313, by decide⟩,⟨64314, by decide⟩,⟨64315, by decide⟩,⟨64316, by decide⟩,⟨64317, by decide⟩,⟨64318, by decide⟩,⟨64319, by decide⟩,⟨64320, by decide⟩,⟨64321, by decide⟩,⟨64322, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64195 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64195 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64195
