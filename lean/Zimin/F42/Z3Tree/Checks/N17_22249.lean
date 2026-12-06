import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22249`: IDs 22249 … 22376

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22249 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22249
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22249, by decide⟩,⟨22250, by decide⟩,⟨22251, by decide⟩,⟨22252, by decide⟩,⟨22253, by decide⟩,⟨22254, by decide⟩,⟨22255, by decide⟩,⟨22256, by decide⟩,⟨22257, by decide⟩,⟨22258, by decide⟩,⟨22259, by decide⟩,⟨22260, by decide⟩,⟨22261, by decide⟩,⟨22262, by decide⟩,⟨22263, by decide⟩,⟨22264, by decide⟩]
def part1 : List (Fin 77381) := [⟨22265, by decide⟩,⟨22266, by decide⟩,⟨22267, by decide⟩,⟨22268, by decide⟩,⟨22269, by decide⟩,⟨22270, by decide⟩,⟨22271, by decide⟩,⟨22272, by decide⟩,⟨22273, by decide⟩,⟨22274, by decide⟩,⟨22275, by decide⟩,⟨22276, by decide⟩,⟨22277, by decide⟩,⟨22278, by decide⟩,⟨22279, by decide⟩,⟨22280, by decide⟩]
def part2 : List (Fin 77381) := [⟨22281, by decide⟩,⟨22282, by decide⟩,⟨22283, by decide⟩,⟨22284, by decide⟩,⟨22285, by decide⟩,⟨22286, by decide⟩,⟨22287, by decide⟩,⟨22288, by decide⟩,⟨22289, by decide⟩,⟨22290, by decide⟩,⟨22291, by decide⟩,⟨22292, by decide⟩,⟨22293, by decide⟩,⟨22294, by decide⟩,⟨22295, by decide⟩,⟨22296, by decide⟩]
def part3 : List (Fin 77381) := [⟨22297, by decide⟩,⟨22298, by decide⟩,⟨22299, by decide⟩,⟨22300, by decide⟩,⟨22301, by decide⟩,⟨22302, by decide⟩,⟨22303, by decide⟩,⟨22304, by decide⟩,⟨22305, by decide⟩,⟨22306, by decide⟩,⟨22307, by decide⟩,⟨22308, by decide⟩,⟨22309, by decide⟩,⟨22310, by decide⟩,⟨22311, by decide⟩,⟨22312, by decide⟩]
def part4 : List (Fin 77381) := [⟨22313, by decide⟩,⟨22314, by decide⟩,⟨22315, by decide⟩,⟨22316, by decide⟩,⟨22317, by decide⟩,⟨22318, by decide⟩,⟨22319, by decide⟩,⟨22320, by decide⟩,⟨22321, by decide⟩,⟨22322, by decide⟩,⟨22323, by decide⟩,⟨22324, by decide⟩,⟨22325, by decide⟩,⟨22326, by decide⟩,⟨22327, by decide⟩,⟨22328, by decide⟩]
def part5 : List (Fin 77381) := [⟨22329, by decide⟩,⟨22330, by decide⟩,⟨22331, by decide⟩,⟨22332, by decide⟩,⟨22333, by decide⟩,⟨22334, by decide⟩,⟨22335, by decide⟩,⟨22336, by decide⟩,⟨22337, by decide⟩,⟨22338, by decide⟩,⟨22339, by decide⟩,⟨22340, by decide⟩,⟨22341, by decide⟩,⟨22342, by decide⟩,⟨22343, by decide⟩,⟨22344, by decide⟩]
def part6 : List (Fin 77381) := [⟨22345, by decide⟩,⟨22346, by decide⟩,⟨22347, by decide⟩,⟨22348, by decide⟩,⟨22349, by decide⟩,⟨22350, by decide⟩,⟨22351, by decide⟩,⟨22352, by decide⟩,⟨22353, by decide⟩,⟨22354, by decide⟩,⟨22355, by decide⟩,⟨22356, by decide⟩,⟨22357, by decide⟩,⟨22358, by decide⟩,⟨22359, by decide⟩,⟨22360, by decide⟩]
def part7 : List (Fin 77381) := [⟨22361, by decide⟩,⟨22362, by decide⟩,⟨22363, by decide⟩,⟨22364, by decide⟩,⟨22365, by decide⟩,⟨22366, by decide⟩,⟨22367, by decide⟩,⟨22368, by decide⟩,⟨22369, by decide⟩,⟨22370, by decide⟩,⟨22371, by decide⟩,⟨22372, by decide⟩,⟨22373, by decide⟩,⟨22374, by decide⟩,⟨22375, by decide⟩,⟨22376, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22249 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22249 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22249
