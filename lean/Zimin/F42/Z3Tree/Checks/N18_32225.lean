import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32225`: IDs 32225 … 32352

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32225 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32225
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32225, by decide⟩,⟨32226, by decide⟩,⟨32227, by decide⟩,⟨32228, by decide⟩,⟨32229, by decide⟩,⟨32230, by decide⟩,⟨32231, by decide⟩,⟨32232, by decide⟩,⟨32233, by decide⟩,⟨32234, by decide⟩,⟨32235, by decide⟩,⟨32236, by decide⟩,⟨32237, by decide⟩,⟨32238, by decide⟩,⟨32239, by decide⟩,⟨32240, by decide⟩]
def part1 : List (Fin 77381) := [⟨32241, by decide⟩,⟨32242, by decide⟩,⟨32243, by decide⟩,⟨32244, by decide⟩,⟨32245, by decide⟩,⟨32246, by decide⟩,⟨32247, by decide⟩,⟨32248, by decide⟩,⟨32249, by decide⟩,⟨32250, by decide⟩,⟨32251, by decide⟩,⟨32252, by decide⟩,⟨32253, by decide⟩,⟨32254, by decide⟩,⟨32255, by decide⟩,⟨32256, by decide⟩]
def part2 : List (Fin 77381) := [⟨32257, by decide⟩,⟨32258, by decide⟩,⟨32259, by decide⟩,⟨32260, by decide⟩,⟨32261, by decide⟩,⟨32262, by decide⟩,⟨32263, by decide⟩,⟨32264, by decide⟩,⟨32265, by decide⟩,⟨32266, by decide⟩,⟨32267, by decide⟩,⟨32268, by decide⟩,⟨32269, by decide⟩,⟨32270, by decide⟩,⟨32271, by decide⟩,⟨32272, by decide⟩]
def part3 : List (Fin 77381) := [⟨32273, by decide⟩,⟨32274, by decide⟩,⟨32275, by decide⟩,⟨32276, by decide⟩,⟨32277, by decide⟩,⟨32278, by decide⟩,⟨32279, by decide⟩,⟨32280, by decide⟩,⟨32281, by decide⟩,⟨32282, by decide⟩,⟨32283, by decide⟩,⟨32284, by decide⟩,⟨32285, by decide⟩,⟨32286, by decide⟩,⟨32287, by decide⟩,⟨32288, by decide⟩]
def part4 : List (Fin 77381) := [⟨32289, by decide⟩,⟨32290, by decide⟩,⟨32291, by decide⟩,⟨32292, by decide⟩,⟨32293, by decide⟩,⟨32294, by decide⟩,⟨32295, by decide⟩,⟨32296, by decide⟩,⟨32297, by decide⟩,⟨32298, by decide⟩,⟨32299, by decide⟩,⟨32300, by decide⟩,⟨32301, by decide⟩,⟨32302, by decide⟩,⟨32303, by decide⟩,⟨32304, by decide⟩]
def part5 : List (Fin 77381) := [⟨32305, by decide⟩,⟨32306, by decide⟩,⟨32307, by decide⟩,⟨32308, by decide⟩,⟨32309, by decide⟩,⟨32310, by decide⟩,⟨32311, by decide⟩,⟨32312, by decide⟩,⟨32313, by decide⟩,⟨32314, by decide⟩,⟨32315, by decide⟩,⟨32316, by decide⟩,⟨32317, by decide⟩,⟨32318, by decide⟩,⟨32319, by decide⟩,⟨32320, by decide⟩]
def part6 : List (Fin 77381) := [⟨32321, by decide⟩,⟨32322, by decide⟩,⟨32323, by decide⟩,⟨32324, by decide⟩,⟨32325, by decide⟩,⟨32326, by decide⟩,⟨32327, by decide⟩,⟨32328, by decide⟩,⟨32329, by decide⟩,⟨32330, by decide⟩,⟨32331, by decide⟩,⟨32332, by decide⟩,⟨32333, by decide⟩,⟨32334, by decide⟩,⟨32335, by decide⟩,⟨32336, by decide⟩]
def part7 : List (Fin 77381) := [⟨32337, by decide⟩,⟨32338, by decide⟩,⟨32339, by decide⟩,⟨32340, by decide⟩,⟨32341, by decide⟩,⟨32342, by decide⟩,⟨32343, by decide⟩,⟨32344, by decide⟩,⟨32345, by decide⟩,⟨32346, by decide⟩,⟨32347, by decide⟩,⟨32348, by decide⟩,⟨32349, by decide⟩,⟨32350, by decide⟩,⟨32351, by decide⟩,⟨32352, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32225 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32225 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32225
