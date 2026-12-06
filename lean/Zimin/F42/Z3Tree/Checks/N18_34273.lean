import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34273`: IDs 34273 … 34400

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34273 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34273
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34273, by decide⟩,⟨34274, by decide⟩,⟨34275, by decide⟩,⟨34276, by decide⟩,⟨34277, by decide⟩,⟨34278, by decide⟩,⟨34279, by decide⟩,⟨34280, by decide⟩,⟨34281, by decide⟩,⟨34282, by decide⟩,⟨34283, by decide⟩,⟨34284, by decide⟩,⟨34285, by decide⟩,⟨34286, by decide⟩,⟨34287, by decide⟩,⟨34288, by decide⟩]
def part1 : List (Fin 77381) := [⟨34289, by decide⟩,⟨34290, by decide⟩,⟨34291, by decide⟩,⟨34292, by decide⟩,⟨34293, by decide⟩,⟨34294, by decide⟩,⟨34295, by decide⟩,⟨34296, by decide⟩,⟨34297, by decide⟩,⟨34298, by decide⟩,⟨34299, by decide⟩,⟨34300, by decide⟩,⟨34301, by decide⟩,⟨34302, by decide⟩,⟨34303, by decide⟩,⟨34304, by decide⟩]
def part2 : List (Fin 77381) := [⟨34305, by decide⟩,⟨34306, by decide⟩,⟨34307, by decide⟩,⟨34308, by decide⟩,⟨34309, by decide⟩,⟨34310, by decide⟩,⟨34311, by decide⟩,⟨34312, by decide⟩,⟨34313, by decide⟩,⟨34314, by decide⟩,⟨34315, by decide⟩,⟨34316, by decide⟩,⟨34317, by decide⟩,⟨34318, by decide⟩,⟨34319, by decide⟩,⟨34320, by decide⟩]
def part3 : List (Fin 77381) := [⟨34321, by decide⟩,⟨34322, by decide⟩,⟨34323, by decide⟩,⟨34324, by decide⟩,⟨34325, by decide⟩,⟨34326, by decide⟩,⟨34327, by decide⟩,⟨34328, by decide⟩,⟨34329, by decide⟩,⟨34330, by decide⟩,⟨34331, by decide⟩,⟨34332, by decide⟩,⟨34333, by decide⟩,⟨34334, by decide⟩,⟨34335, by decide⟩,⟨34336, by decide⟩]
def part4 : List (Fin 77381) := [⟨34337, by decide⟩,⟨34338, by decide⟩,⟨34339, by decide⟩,⟨34340, by decide⟩,⟨34341, by decide⟩,⟨34342, by decide⟩,⟨34343, by decide⟩,⟨34344, by decide⟩,⟨34345, by decide⟩,⟨34346, by decide⟩,⟨34347, by decide⟩,⟨34348, by decide⟩,⟨34349, by decide⟩,⟨34350, by decide⟩,⟨34351, by decide⟩,⟨34352, by decide⟩]
def part5 : List (Fin 77381) := [⟨34353, by decide⟩,⟨34354, by decide⟩,⟨34355, by decide⟩,⟨34356, by decide⟩,⟨34357, by decide⟩,⟨34358, by decide⟩,⟨34359, by decide⟩,⟨34360, by decide⟩,⟨34361, by decide⟩,⟨34362, by decide⟩,⟨34363, by decide⟩,⟨34364, by decide⟩,⟨34365, by decide⟩,⟨34366, by decide⟩,⟨34367, by decide⟩,⟨34368, by decide⟩]
def part6 : List (Fin 77381) := [⟨34369, by decide⟩,⟨34370, by decide⟩,⟨34371, by decide⟩,⟨34372, by decide⟩,⟨34373, by decide⟩,⟨34374, by decide⟩,⟨34375, by decide⟩,⟨34376, by decide⟩,⟨34377, by decide⟩,⟨34378, by decide⟩,⟨34379, by decide⟩,⟨34380, by decide⟩,⟨34381, by decide⟩,⟨34382, by decide⟩,⟨34383, by decide⟩,⟨34384, by decide⟩]
def part7 : List (Fin 77381) := [⟨34385, by decide⟩,⟨34386, by decide⟩,⟨34387, by decide⟩,⟨34388, by decide⟩,⟨34389, by decide⟩,⟨34390, by decide⟩,⟨34391, by decide⟩,⟨34392, by decide⟩,⟨34393, by decide⟩,⟨34394, by decide⟩,⟨34395, by decide⟩,⟨34396, by decide⟩,⟨34397, by decide⟩,⟨34398, by decide⟩,⟨34399, by decide⟩,⟨34400, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34273 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34273 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34273
