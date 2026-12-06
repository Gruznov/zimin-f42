import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63299`: IDs 63299 … 63426

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63299 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63299
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63299, by decide⟩,⟨63300, by decide⟩,⟨63301, by decide⟩,⟨63302, by decide⟩,⟨63303, by decide⟩,⟨63304, by decide⟩,⟨63305, by decide⟩,⟨63306, by decide⟩,⟨63307, by decide⟩,⟨63308, by decide⟩,⟨63309, by decide⟩,⟨63310, by decide⟩,⟨63311, by decide⟩,⟨63312, by decide⟩,⟨63313, by decide⟩,⟨63314, by decide⟩]
def part1 : List (Fin 77381) := [⟨63315, by decide⟩,⟨63316, by decide⟩,⟨63317, by decide⟩,⟨63318, by decide⟩,⟨63319, by decide⟩,⟨63320, by decide⟩,⟨63321, by decide⟩,⟨63322, by decide⟩,⟨63323, by decide⟩,⟨63324, by decide⟩,⟨63325, by decide⟩,⟨63326, by decide⟩,⟨63327, by decide⟩,⟨63328, by decide⟩,⟨63329, by decide⟩,⟨63330, by decide⟩]
def part2 : List (Fin 77381) := [⟨63331, by decide⟩,⟨63332, by decide⟩,⟨63333, by decide⟩,⟨63334, by decide⟩,⟨63335, by decide⟩,⟨63336, by decide⟩,⟨63337, by decide⟩,⟨63338, by decide⟩,⟨63339, by decide⟩,⟨63340, by decide⟩,⟨63341, by decide⟩,⟨63342, by decide⟩,⟨63343, by decide⟩,⟨63344, by decide⟩,⟨63345, by decide⟩,⟨63346, by decide⟩]
def part3 : List (Fin 77381) := [⟨63347, by decide⟩,⟨63348, by decide⟩,⟨63349, by decide⟩,⟨63350, by decide⟩,⟨63351, by decide⟩,⟨63352, by decide⟩,⟨63353, by decide⟩,⟨63354, by decide⟩,⟨63355, by decide⟩,⟨63356, by decide⟩,⟨63357, by decide⟩,⟨63358, by decide⟩,⟨63359, by decide⟩,⟨63360, by decide⟩,⟨63361, by decide⟩,⟨63362, by decide⟩]
def part4 : List (Fin 77381) := [⟨63363, by decide⟩,⟨63364, by decide⟩,⟨63365, by decide⟩,⟨63366, by decide⟩,⟨63367, by decide⟩,⟨63368, by decide⟩,⟨63369, by decide⟩,⟨63370, by decide⟩,⟨63371, by decide⟩,⟨63372, by decide⟩,⟨63373, by decide⟩,⟨63374, by decide⟩,⟨63375, by decide⟩,⟨63376, by decide⟩,⟨63377, by decide⟩,⟨63378, by decide⟩]
def part5 : List (Fin 77381) := [⟨63379, by decide⟩,⟨63380, by decide⟩,⟨63381, by decide⟩,⟨63382, by decide⟩,⟨63383, by decide⟩,⟨63384, by decide⟩,⟨63385, by decide⟩,⟨63386, by decide⟩,⟨63387, by decide⟩,⟨63388, by decide⟩,⟨63389, by decide⟩,⟨63390, by decide⟩,⟨63391, by decide⟩,⟨63392, by decide⟩,⟨63393, by decide⟩,⟨63394, by decide⟩]
def part6 : List (Fin 77381) := [⟨63395, by decide⟩,⟨63396, by decide⟩,⟨63397, by decide⟩,⟨63398, by decide⟩,⟨63399, by decide⟩,⟨63400, by decide⟩,⟨63401, by decide⟩,⟨63402, by decide⟩,⟨63403, by decide⟩,⟨63404, by decide⟩,⟨63405, by decide⟩,⟨63406, by decide⟩,⟨63407, by decide⟩,⟨63408, by decide⟩,⟨63409, by decide⟩,⟨63410, by decide⟩]
def part7 : List (Fin 77381) := [⟨63411, by decide⟩,⟨63412, by decide⟩,⟨63413, by decide⟩,⟨63414, by decide⟩,⟨63415, by decide⟩,⟨63416, by decide⟩,⟨63417, by decide⟩,⟨63418, by decide⟩,⟨63419, by decide⟩,⟨63420, by decide⟩,⟨63421, by decide⟩,⟨63422, by decide⟩,⟨63423, by decide⟩,⟨63424, by decide⟩,⟨63425, by decide⟩,⟨63426, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63299 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63299 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63299
