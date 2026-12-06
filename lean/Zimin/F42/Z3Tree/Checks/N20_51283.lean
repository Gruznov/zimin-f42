import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51283`: IDs 51283 … 51410

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51283 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51283
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51283, by decide⟩,⟨51284, by decide⟩,⟨51285, by decide⟩,⟨51286, by decide⟩,⟨51287, by decide⟩,⟨51288, by decide⟩,⟨51289, by decide⟩,⟨51290, by decide⟩,⟨51291, by decide⟩,⟨51292, by decide⟩,⟨51293, by decide⟩,⟨51294, by decide⟩,⟨51295, by decide⟩,⟨51296, by decide⟩,⟨51297, by decide⟩,⟨51298, by decide⟩]
def part1 : List (Fin 77381) := [⟨51299, by decide⟩,⟨51300, by decide⟩,⟨51301, by decide⟩,⟨51302, by decide⟩,⟨51303, by decide⟩,⟨51304, by decide⟩,⟨51305, by decide⟩,⟨51306, by decide⟩,⟨51307, by decide⟩,⟨51308, by decide⟩,⟨51309, by decide⟩,⟨51310, by decide⟩,⟨51311, by decide⟩,⟨51312, by decide⟩,⟨51313, by decide⟩,⟨51314, by decide⟩]
def part2 : List (Fin 77381) := [⟨51315, by decide⟩,⟨51316, by decide⟩,⟨51317, by decide⟩,⟨51318, by decide⟩,⟨51319, by decide⟩,⟨51320, by decide⟩,⟨51321, by decide⟩,⟨51322, by decide⟩,⟨51323, by decide⟩,⟨51324, by decide⟩,⟨51325, by decide⟩,⟨51326, by decide⟩,⟨51327, by decide⟩,⟨51328, by decide⟩,⟨51329, by decide⟩,⟨51330, by decide⟩]
def part3 : List (Fin 77381) := [⟨51331, by decide⟩,⟨51332, by decide⟩,⟨51333, by decide⟩,⟨51334, by decide⟩,⟨51335, by decide⟩,⟨51336, by decide⟩,⟨51337, by decide⟩,⟨51338, by decide⟩,⟨51339, by decide⟩,⟨51340, by decide⟩,⟨51341, by decide⟩,⟨51342, by decide⟩,⟨51343, by decide⟩,⟨51344, by decide⟩,⟨51345, by decide⟩,⟨51346, by decide⟩]
def part4 : List (Fin 77381) := [⟨51347, by decide⟩,⟨51348, by decide⟩,⟨51349, by decide⟩,⟨51350, by decide⟩,⟨51351, by decide⟩,⟨51352, by decide⟩,⟨51353, by decide⟩,⟨51354, by decide⟩,⟨51355, by decide⟩,⟨51356, by decide⟩,⟨51357, by decide⟩,⟨51358, by decide⟩,⟨51359, by decide⟩,⟨51360, by decide⟩,⟨51361, by decide⟩,⟨51362, by decide⟩]
def part5 : List (Fin 77381) := [⟨51363, by decide⟩,⟨51364, by decide⟩,⟨51365, by decide⟩,⟨51366, by decide⟩,⟨51367, by decide⟩,⟨51368, by decide⟩,⟨51369, by decide⟩,⟨51370, by decide⟩,⟨51371, by decide⟩,⟨51372, by decide⟩,⟨51373, by decide⟩,⟨51374, by decide⟩,⟨51375, by decide⟩,⟨51376, by decide⟩,⟨51377, by decide⟩,⟨51378, by decide⟩]
def part6 : List (Fin 77381) := [⟨51379, by decide⟩,⟨51380, by decide⟩,⟨51381, by decide⟩,⟨51382, by decide⟩,⟨51383, by decide⟩,⟨51384, by decide⟩,⟨51385, by decide⟩,⟨51386, by decide⟩,⟨51387, by decide⟩,⟨51388, by decide⟩,⟨51389, by decide⟩,⟨51390, by decide⟩,⟨51391, by decide⟩,⟨51392, by decide⟩,⟨51393, by decide⟩,⟨51394, by decide⟩]
def part7 : List (Fin 77381) := [⟨51395, by decide⟩,⟨51396, by decide⟩,⟨51397, by decide⟩,⟨51398, by decide⟩,⟨51399, by decide⟩,⟨51400, by decide⟩,⟨51401, by decide⟩,⟨51402, by decide⟩,⟨51403, by decide⟩,⟨51404, by decide⟩,⟨51405, by decide⟩,⟨51406, by decide⟩,⟨51407, by decide⟩,⟨51408, by decide⟩,⟨51409, by decide⟩,⟨51410, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51283 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51283 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51283
