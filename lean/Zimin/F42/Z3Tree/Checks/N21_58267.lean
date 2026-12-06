import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58267`: IDs 58267 … 58394

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58267 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58267
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58267, by decide⟩,⟨58268, by decide⟩,⟨58269, by decide⟩,⟨58270, by decide⟩,⟨58271, by decide⟩,⟨58272, by decide⟩,⟨58273, by decide⟩,⟨58274, by decide⟩,⟨58275, by decide⟩,⟨58276, by decide⟩,⟨58277, by decide⟩,⟨58278, by decide⟩,⟨58279, by decide⟩,⟨58280, by decide⟩,⟨58281, by decide⟩,⟨58282, by decide⟩]
def part1 : List (Fin 77381) := [⟨58283, by decide⟩,⟨58284, by decide⟩,⟨58285, by decide⟩,⟨58286, by decide⟩,⟨58287, by decide⟩,⟨58288, by decide⟩,⟨58289, by decide⟩,⟨58290, by decide⟩,⟨58291, by decide⟩,⟨58292, by decide⟩,⟨58293, by decide⟩,⟨58294, by decide⟩,⟨58295, by decide⟩,⟨58296, by decide⟩,⟨58297, by decide⟩,⟨58298, by decide⟩]
def part2 : List (Fin 77381) := [⟨58299, by decide⟩,⟨58300, by decide⟩,⟨58301, by decide⟩,⟨58302, by decide⟩,⟨58303, by decide⟩,⟨58304, by decide⟩,⟨58305, by decide⟩,⟨58306, by decide⟩,⟨58307, by decide⟩,⟨58308, by decide⟩,⟨58309, by decide⟩,⟨58310, by decide⟩,⟨58311, by decide⟩,⟨58312, by decide⟩,⟨58313, by decide⟩,⟨58314, by decide⟩]
def part3 : List (Fin 77381) := [⟨58315, by decide⟩,⟨58316, by decide⟩,⟨58317, by decide⟩,⟨58318, by decide⟩,⟨58319, by decide⟩,⟨58320, by decide⟩,⟨58321, by decide⟩,⟨58322, by decide⟩,⟨58323, by decide⟩,⟨58324, by decide⟩,⟨58325, by decide⟩,⟨58326, by decide⟩,⟨58327, by decide⟩,⟨58328, by decide⟩,⟨58329, by decide⟩,⟨58330, by decide⟩]
def part4 : List (Fin 77381) := [⟨58331, by decide⟩,⟨58332, by decide⟩,⟨58333, by decide⟩,⟨58334, by decide⟩,⟨58335, by decide⟩,⟨58336, by decide⟩,⟨58337, by decide⟩,⟨58338, by decide⟩,⟨58339, by decide⟩,⟨58340, by decide⟩,⟨58341, by decide⟩,⟨58342, by decide⟩,⟨58343, by decide⟩,⟨58344, by decide⟩,⟨58345, by decide⟩,⟨58346, by decide⟩]
def part5 : List (Fin 77381) := [⟨58347, by decide⟩,⟨58348, by decide⟩,⟨58349, by decide⟩,⟨58350, by decide⟩,⟨58351, by decide⟩,⟨58352, by decide⟩,⟨58353, by decide⟩,⟨58354, by decide⟩,⟨58355, by decide⟩,⟨58356, by decide⟩,⟨58357, by decide⟩,⟨58358, by decide⟩,⟨58359, by decide⟩,⟨58360, by decide⟩,⟨58361, by decide⟩,⟨58362, by decide⟩]
def part6 : List (Fin 77381) := [⟨58363, by decide⟩,⟨58364, by decide⟩,⟨58365, by decide⟩,⟨58366, by decide⟩,⟨58367, by decide⟩,⟨58368, by decide⟩,⟨58369, by decide⟩,⟨58370, by decide⟩,⟨58371, by decide⟩,⟨58372, by decide⟩,⟨58373, by decide⟩,⟨58374, by decide⟩,⟨58375, by decide⟩,⟨58376, by decide⟩,⟨58377, by decide⟩,⟨58378, by decide⟩]
def part7 : List (Fin 77381) := [⟨58379, by decide⟩,⟨58380, by decide⟩,⟨58381, by decide⟩,⟨58382, by decide⟩,⟨58383, by decide⟩,⟨58384, by decide⟩,⟨58385, by decide⟩,⟨58386, by decide⟩,⟨58387, by decide⟩,⟨58388, by decide⟩,⟨58389, by decide⟩,⟨58390, by decide⟩,⟨58391, by decide⟩,⟨58392, by decide⟩,⟨58393, by decide⟩,⟨58394, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58267 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58267 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58267
