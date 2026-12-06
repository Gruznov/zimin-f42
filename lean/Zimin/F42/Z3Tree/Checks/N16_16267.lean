import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16267`: IDs 16267 … 16394

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16267 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16267
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16267, by decide⟩,⟨16268, by decide⟩,⟨16269, by decide⟩,⟨16270, by decide⟩,⟨16271, by decide⟩,⟨16272, by decide⟩,⟨16273, by decide⟩,⟨16274, by decide⟩,⟨16275, by decide⟩,⟨16276, by decide⟩,⟨16277, by decide⟩,⟨16278, by decide⟩,⟨16279, by decide⟩,⟨16280, by decide⟩,⟨16281, by decide⟩,⟨16282, by decide⟩]
def part1 : List (Fin 77381) := [⟨16283, by decide⟩,⟨16284, by decide⟩,⟨16285, by decide⟩,⟨16286, by decide⟩,⟨16287, by decide⟩,⟨16288, by decide⟩,⟨16289, by decide⟩,⟨16290, by decide⟩,⟨16291, by decide⟩,⟨16292, by decide⟩,⟨16293, by decide⟩,⟨16294, by decide⟩,⟨16295, by decide⟩,⟨16296, by decide⟩,⟨16297, by decide⟩,⟨16298, by decide⟩]
def part2 : List (Fin 77381) := [⟨16299, by decide⟩,⟨16300, by decide⟩,⟨16301, by decide⟩,⟨16302, by decide⟩,⟨16303, by decide⟩,⟨16304, by decide⟩,⟨16305, by decide⟩,⟨16306, by decide⟩,⟨16307, by decide⟩,⟨16308, by decide⟩,⟨16309, by decide⟩,⟨16310, by decide⟩,⟨16311, by decide⟩,⟨16312, by decide⟩,⟨16313, by decide⟩,⟨16314, by decide⟩]
def part3 : List (Fin 77381) := [⟨16315, by decide⟩,⟨16316, by decide⟩,⟨16317, by decide⟩,⟨16318, by decide⟩,⟨16319, by decide⟩,⟨16320, by decide⟩,⟨16321, by decide⟩,⟨16322, by decide⟩,⟨16323, by decide⟩,⟨16324, by decide⟩,⟨16325, by decide⟩,⟨16326, by decide⟩,⟨16327, by decide⟩,⟨16328, by decide⟩,⟨16329, by decide⟩,⟨16330, by decide⟩]
def part4 : List (Fin 77381) := [⟨16331, by decide⟩,⟨16332, by decide⟩,⟨16333, by decide⟩,⟨16334, by decide⟩,⟨16335, by decide⟩,⟨16336, by decide⟩,⟨16337, by decide⟩,⟨16338, by decide⟩,⟨16339, by decide⟩,⟨16340, by decide⟩,⟨16341, by decide⟩,⟨16342, by decide⟩,⟨16343, by decide⟩,⟨16344, by decide⟩,⟨16345, by decide⟩,⟨16346, by decide⟩]
def part5 : List (Fin 77381) := [⟨16347, by decide⟩,⟨16348, by decide⟩,⟨16349, by decide⟩,⟨16350, by decide⟩,⟨16351, by decide⟩,⟨16352, by decide⟩,⟨16353, by decide⟩,⟨16354, by decide⟩,⟨16355, by decide⟩,⟨16356, by decide⟩,⟨16357, by decide⟩,⟨16358, by decide⟩,⟨16359, by decide⟩,⟨16360, by decide⟩,⟨16361, by decide⟩,⟨16362, by decide⟩]
def part6 : List (Fin 77381) := [⟨16363, by decide⟩,⟨16364, by decide⟩,⟨16365, by decide⟩,⟨16366, by decide⟩,⟨16367, by decide⟩,⟨16368, by decide⟩,⟨16369, by decide⟩,⟨16370, by decide⟩,⟨16371, by decide⟩,⟨16372, by decide⟩,⟨16373, by decide⟩,⟨16374, by decide⟩,⟨16375, by decide⟩,⟨16376, by decide⟩,⟨16377, by decide⟩,⟨16378, by decide⟩]
def part7 : List (Fin 77381) := [⟨16379, by decide⟩,⟨16380, by decide⟩,⟨16381, by decide⟩,⟨16382, by decide⟩,⟨16383, by decide⟩,⟨16384, by decide⟩,⟨16385, by decide⟩,⟨16386, by decide⟩,⟨16387, by decide⟩,⟨16388, by decide⟩,⟨16389, by decide⟩,⟨16390, by decide⟩,⟨16391, by decide⟩,⟨16392, by decide⟩,⟨16393, by decide⟩,⟨16394, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16267 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16267 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16267
