import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70235`: IDs 70235 … 70362

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70235 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70235
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70235, by decide⟩,⟨70236, by decide⟩,⟨70237, by decide⟩,⟨70238, by decide⟩,⟨70239, by decide⟩,⟨70240, by decide⟩,⟨70241, by decide⟩,⟨70242, by decide⟩,⟨70243, by decide⟩,⟨70244, by decide⟩,⟨70245, by decide⟩,⟨70246, by decide⟩,⟨70247, by decide⟩,⟨70248, by decide⟩,⟨70249, by decide⟩,⟨70250, by decide⟩]
def part1 : List (Fin 77381) := [⟨70251, by decide⟩,⟨70252, by decide⟩,⟨70253, by decide⟩,⟨70254, by decide⟩,⟨70255, by decide⟩,⟨70256, by decide⟩,⟨70257, by decide⟩,⟨70258, by decide⟩,⟨70259, by decide⟩,⟨70260, by decide⟩,⟨70261, by decide⟩,⟨70262, by decide⟩,⟨70263, by decide⟩,⟨70264, by decide⟩,⟨70265, by decide⟩,⟨70266, by decide⟩]
def part2 : List (Fin 77381) := [⟨70267, by decide⟩,⟨70268, by decide⟩,⟨70269, by decide⟩,⟨70270, by decide⟩,⟨70271, by decide⟩,⟨70272, by decide⟩,⟨70273, by decide⟩,⟨70274, by decide⟩,⟨70275, by decide⟩,⟨70276, by decide⟩,⟨70277, by decide⟩,⟨70278, by decide⟩,⟨70279, by decide⟩,⟨70280, by decide⟩,⟨70281, by decide⟩,⟨70282, by decide⟩]
def part3 : List (Fin 77381) := [⟨70283, by decide⟩,⟨70284, by decide⟩,⟨70285, by decide⟩,⟨70286, by decide⟩,⟨70287, by decide⟩,⟨70288, by decide⟩,⟨70289, by decide⟩,⟨70290, by decide⟩,⟨70291, by decide⟩,⟨70292, by decide⟩,⟨70293, by decide⟩,⟨70294, by decide⟩,⟨70295, by decide⟩,⟨70296, by decide⟩,⟨70297, by decide⟩,⟨70298, by decide⟩]
def part4 : List (Fin 77381) := [⟨70299, by decide⟩,⟨70300, by decide⟩,⟨70301, by decide⟩,⟨70302, by decide⟩,⟨70303, by decide⟩,⟨70304, by decide⟩,⟨70305, by decide⟩,⟨70306, by decide⟩,⟨70307, by decide⟩,⟨70308, by decide⟩,⟨70309, by decide⟩,⟨70310, by decide⟩,⟨70311, by decide⟩,⟨70312, by decide⟩,⟨70313, by decide⟩,⟨70314, by decide⟩]
def part5 : List (Fin 77381) := [⟨70315, by decide⟩,⟨70316, by decide⟩,⟨70317, by decide⟩,⟨70318, by decide⟩,⟨70319, by decide⟩,⟨70320, by decide⟩,⟨70321, by decide⟩,⟨70322, by decide⟩,⟨70323, by decide⟩,⟨70324, by decide⟩,⟨70325, by decide⟩,⟨70326, by decide⟩,⟨70327, by decide⟩,⟨70328, by decide⟩,⟨70329, by decide⟩,⟨70330, by decide⟩]
def part6 : List (Fin 77381) := [⟨70331, by decide⟩,⟨70332, by decide⟩,⟨70333, by decide⟩,⟨70334, by decide⟩,⟨70335, by decide⟩,⟨70336, by decide⟩,⟨70337, by decide⟩,⟨70338, by decide⟩,⟨70339, by decide⟩,⟨70340, by decide⟩,⟨70341, by decide⟩,⟨70342, by decide⟩,⟨70343, by decide⟩,⟨70344, by decide⟩,⟨70345, by decide⟩,⟨70346, by decide⟩]
def part7 : List (Fin 77381) := [⟨70347, by decide⟩,⟨70348, by decide⟩,⟨70349, by decide⟩,⟨70350, by decide⟩,⟨70351, by decide⟩,⟨70352, by decide⟩,⟨70353, by decide⟩,⟨70354, by decide⟩,⟨70355, by decide⟩,⟨70356, by decide⟩,⟨70357, by decide⟩,⟨70358, by decide⟩,⟨70359, by decide⟩,⟨70360, by decide⟩,⟨70361, by decide⟩,⟨70362, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70235 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70235 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70235
