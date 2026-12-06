import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14231`: IDs 14231 … 14358

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14231 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14231
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14231, by decide⟩,⟨14232, by decide⟩,⟨14233, by decide⟩,⟨14234, by decide⟩,⟨14235, by decide⟩,⟨14236, by decide⟩,⟨14237, by decide⟩,⟨14238, by decide⟩,⟨14239, by decide⟩,⟨14240, by decide⟩,⟨14241, by decide⟩,⟨14242, by decide⟩,⟨14243, by decide⟩,⟨14244, by decide⟩,⟨14245, by decide⟩,⟨14246, by decide⟩]
def part1 : List (Fin 77381) := [⟨14247, by decide⟩,⟨14248, by decide⟩,⟨14249, by decide⟩,⟨14250, by decide⟩,⟨14251, by decide⟩,⟨14252, by decide⟩,⟨14253, by decide⟩,⟨14254, by decide⟩,⟨14255, by decide⟩,⟨14256, by decide⟩,⟨14257, by decide⟩,⟨14258, by decide⟩,⟨14259, by decide⟩,⟨14260, by decide⟩,⟨14261, by decide⟩,⟨14262, by decide⟩]
def part2 : List (Fin 77381) := [⟨14263, by decide⟩,⟨14264, by decide⟩,⟨14265, by decide⟩,⟨14266, by decide⟩,⟨14267, by decide⟩,⟨14268, by decide⟩,⟨14269, by decide⟩,⟨14270, by decide⟩,⟨14271, by decide⟩,⟨14272, by decide⟩,⟨14273, by decide⟩,⟨14274, by decide⟩,⟨14275, by decide⟩,⟨14276, by decide⟩,⟨14277, by decide⟩,⟨14278, by decide⟩]
def part3 : List (Fin 77381) := [⟨14279, by decide⟩,⟨14280, by decide⟩,⟨14281, by decide⟩,⟨14282, by decide⟩,⟨14283, by decide⟩,⟨14284, by decide⟩,⟨14285, by decide⟩,⟨14286, by decide⟩,⟨14287, by decide⟩,⟨14288, by decide⟩,⟨14289, by decide⟩,⟨14290, by decide⟩,⟨14291, by decide⟩,⟨14292, by decide⟩,⟨14293, by decide⟩,⟨14294, by decide⟩]
def part4 : List (Fin 77381) := [⟨14295, by decide⟩,⟨14296, by decide⟩,⟨14297, by decide⟩,⟨14298, by decide⟩,⟨14299, by decide⟩,⟨14300, by decide⟩,⟨14301, by decide⟩,⟨14302, by decide⟩,⟨14303, by decide⟩,⟨14304, by decide⟩,⟨14305, by decide⟩,⟨14306, by decide⟩,⟨14307, by decide⟩,⟨14308, by decide⟩,⟨14309, by decide⟩,⟨14310, by decide⟩]
def part5 : List (Fin 77381) := [⟨14311, by decide⟩,⟨14312, by decide⟩,⟨14313, by decide⟩,⟨14314, by decide⟩,⟨14315, by decide⟩,⟨14316, by decide⟩,⟨14317, by decide⟩,⟨14318, by decide⟩,⟨14319, by decide⟩,⟨14320, by decide⟩,⟨14321, by decide⟩,⟨14322, by decide⟩,⟨14323, by decide⟩,⟨14324, by decide⟩,⟨14325, by decide⟩,⟨14326, by decide⟩]
def part6 : List (Fin 77381) := [⟨14327, by decide⟩,⟨14328, by decide⟩,⟨14329, by decide⟩,⟨14330, by decide⟩,⟨14331, by decide⟩,⟨14332, by decide⟩,⟨14333, by decide⟩,⟨14334, by decide⟩,⟨14335, by decide⟩,⟨14336, by decide⟩,⟨14337, by decide⟩,⟨14338, by decide⟩,⟨14339, by decide⟩,⟨14340, by decide⟩,⟨14341, by decide⟩,⟨14342, by decide⟩]
def part7 : List (Fin 77381) := [⟨14343, by decide⟩,⟨14344, by decide⟩,⟨14345, by decide⟩,⟨14346, by decide⟩,⟨14347, by decide⟩,⟨14348, by decide⟩,⟨14349, by decide⟩,⟨14350, by decide⟩,⟨14351, by decide⟩,⟨14352, by decide⟩,⟨14353, by decide⟩,⟨14354, by decide⟩,⟨14355, by decide⟩,⟨14356, by decide⟩,⟨14357, by decide⟩,⟨14358, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14231 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14231 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14231
