import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59291`: IDs 59291 … 59418

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59291 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59291
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59291, by decide⟩,⟨59292, by decide⟩,⟨59293, by decide⟩,⟨59294, by decide⟩,⟨59295, by decide⟩,⟨59296, by decide⟩,⟨59297, by decide⟩,⟨59298, by decide⟩,⟨59299, by decide⟩,⟨59300, by decide⟩,⟨59301, by decide⟩,⟨59302, by decide⟩,⟨59303, by decide⟩,⟨59304, by decide⟩,⟨59305, by decide⟩,⟨59306, by decide⟩]
def part1 : List (Fin 77381) := [⟨59307, by decide⟩,⟨59308, by decide⟩,⟨59309, by decide⟩,⟨59310, by decide⟩,⟨59311, by decide⟩,⟨59312, by decide⟩,⟨59313, by decide⟩,⟨59314, by decide⟩,⟨59315, by decide⟩,⟨59316, by decide⟩,⟨59317, by decide⟩,⟨59318, by decide⟩,⟨59319, by decide⟩,⟨59320, by decide⟩,⟨59321, by decide⟩,⟨59322, by decide⟩]
def part2 : List (Fin 77381) := [⟨59323, by decide⟩,⟨59324, by decide⟩,⟨59325, by decide⟩,⟨59326, by decide⟩,⟨59327, by decide⟩,⟨59328, by decide⟩,⟨59329, by decide⟩,⟨59330, by decide⟩,⟨59331, by decide⟩,⟨59332, by decide⟩,⟨59333, by decide⟩,⟨59334, by decide⟩,⟨59335, by decide⟩,⟨59336, by decide⟩,⟨59337, by decide⟩,⟨59338, by decide⟩]
def part3 : List (Fin 77381) := [⟨59339, by decide⟩,⟨59340, by decide⟩,⟨59341, by decide⟩,⟨59342, by decide⟩,⟨59343, by decide⟩,⟨59344, by decide⟩,⟨59345, by decide⟩,⟨59346, by decide⟩,⟨59347, by decide⟩,⟨59348, by decide⟩,⟨59349, by decide⟩,⟨59350, by decide⟩,⟨59351, by decide⟩,⟨59352, by decide⟩,⟨59353, by decide⟩,⟨59354, by decide⟩]
def part4 : List (Fin 77381) := [⟨59355, by decide⟩,⟨59356, by decide⟩,⟨59357, by decide⟩,⟨59358, by decide⟩,⟨59359, by decide⟩,⟨59360, by decide⟩,⟨59361, by decide⟩,⟨59362, by decide⟩,⟨59363, by decide⟩,⟨59364, by decide⟩,⟨59365, by decide⟩,⟨59366, by decide⟩,⟨59367, by decide⟩,⟨59368, by decide⟩,⟨59369, by decide⟩,⟨59370, by decide⟩]
def part5 : List (Fin 77381) := [⟨59371, by decide⟩,⟨59372, by decide⟩,⟨59373, by decide⟩,⟨59374, by decide⟩,⟨59375, by decide⟩,⟨59376, by decide⟩,⟨59377, by decide⟩,⟨59378, by decide⟩,⟨59379, by decide⟩,⟨59380, by decide⟩,⟨59381, by decide⟩,⟨59382, by decide⟩,⟨59383, by decide⟩,⟨59384, by decide⟩,⟨59385, by decide⟩,⟨59386, by decide⟩]
def part6 : List (Fin 77381) := [⟨59387, by decide⟩,⟨59388, by decide⟩,⟨59389, by decide⟩,⟨59390, by decide⟩,⟨59391, by decide⟩,⟨59392, by decide⟩,⟨59393, by decide⟩,⟨59394, by decide⟩,⟨59395, by decide⟩,⟨59396, by decide⟩,⟨59397, by decide⟩,⟨59398, by decide⟩,⟨59399, by decide⟩,⟨59400, by decide⟩,⟨59401, by decide⟩,⟨59402, by decide⟩]
def part7 : List (Fin 77381) := [⟨59403, by decide⟩,⟨59404, by decide⟩,⟨59405, by decide⟩,⟨59406, by decide⟩,⟨59407, by decide⟩,⟨59408, by decide⟩,⟨59409, by decide⟩,⟨59410, by decide⟩,⟨59411, by decide⟩,⟨59412, by decide⟩,⟨59413, by decide⟩,⟨59414, by decide⟩,⟨59415, by decide⟩,⟨59416, by decide⟩,⟨59417, by decide⟩,⟨59418, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59291 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59291 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59291
