import Zimin.F42.Z3Full.Table303

/-!
# Z3Full — node checks `Node20`: IDs 46291 … 46418

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over
`blockIds 46291 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Node20
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨46291, by decide⟩,⟨46292, by decide⟩,⟨46293, by decide⟩,⟨46294, by decide⟩,⟨46295, by decide⟩,⟨46296, by decide⟩,⟨46297, by decide⟩,⟨46298, by decide⟩,⟨46299, by decide⟩,⟨46300, by decide⟩,⟨46301, by decide⟩,⟨46302, by decide⟩,⟨46303, by decide⟩,⟨46304, by decide⟩,⟨46305, by decide⟩,⟨46306, by decide⟩]
def part1 : List (Fin 77381) := [⟨46307, by decide⟩,⟨46308, by decide⟩,⟨46309, by decide⟩,⟨46310, by decide⟩,⟨46311, by decide⟩,⟨46312, by decide⟩,⟨46313, by decide⟩,⟨46314, by decide⟩,⟨46315, by decide⟩,⟨46316, by decide⟩,⟨46317, by decide⟩,⟨46318, by decide⟩,⟨46319, by decide⟩,⟨46320, by decide⟩,⟨46321, by decide⟩,⟨46322, by decide⟩]
def part2 : List (Fin 77381) := [⟨46323, by decide⟩,⟨46324, by decide⟩,⟨46325, by decide⟩,⟨46326, by decide⟩,⟨46327, by decide⟩,⟨46328, by decide⟩,⟨46329, by decide⟩,⟨46330, by decide⟩,⟨46331, by decide⟩,⟨46332, by decide⟩,⟨46333, by decide⟩,⟨46334, by decide⟩,⟨46335, by decide⟩,⟨46336, by decide⟩,⟨46337, by decide⟩,⟨46338, by decide⟩]
def part3 : List (Fin 77381) := [⟨46339, by decide⟩,⟨46340, by decide⟩,⟨46341, by decide⟩,⟨46342, by decide⟩,⟨46343, by decide⟩,⟨46344, by decide⟩,⟨46345, by decide⟩,⟨46346, by decide⟩,⟨46347, by decide⟩,⟨46348, by decide⟩,⟨46349, by decide⟩,⟨46350, by decide⟩,⟨46351, by decide⟩,⟨46352, by decide⟩,⟨46353, by decide⟩,⟨46354, by decide⟩]
def part4 : List (Fin 77381) := [⟨46355, by decide⟩,⟨46356, by decide⟩,⟨46357, by decide⟩,⟨46358, by decide⟩,⟨46359, by decide⟩,⟨46360, by decide⟩,⟨46361, by decide⟩,⟨46362, by decide⟩,⟨46363, by decide⟩,⟨46364, by decide⟩,⟨46365, by decide⟩,⟨46366, by decide⟩,⟨46367, by decide⟩,⟨46368, by decide⟩,⟨46369, by decide⟩,⟨46370, by decide⟩]
def part5 : List (Fin 77381) := [⟨46371, by decide⟩,⟨46372, by decide⟩,⟨46373, by decide⟩,⟨46374, by decide⟩,⟨46375, by decide⟩,⟨46376, by decide⟩,⟨46377, by decide⟩,⟨46378, by decide⟩,⟨46379, by decide⟩,⟨46380, by decide⟩,⟨46381, by decide⟩,⟨46382, by decide⟩,⟨46383, by decide⟩,⟨46384, by decide⟩,⟨46385, by decide⟩,⟨46386, by decide⟩]
def part6 : List (Fin 77381) := [⟨46387, by decide⟩,⟨46388, by decide⟩,⟨46389, by decide⟩,⟨46390, by decide⟩,⟨46391, by decide⟩,⟨46392, by decide⟩,⟨46393, by decide⟩,⟨46394, by decide⟩,⟨46395, by decide⟩,⟨46396, by decide⟩,⟨46397, by decide⟩,⟨46398, by decide⟩,⟨46399, by decide⟩,⟨46400, by decide⟩,⟨46401, by decide⟩,⟨46402, by decide⟩]
def part7 : List (Fin 77381) := [⟨46403, by decide⟩,⟨46404, by decide⟩,⟨46405, by decide⟩,⟨46406, by decide⟩,⟨46407, by decide⟩,⟨46408, by decide⟩,⟨46409, by decide⟩,⟨46410, by decide⟩,⟨46411, by decide⟩,⟨46412, by decide⟩,⟨46413, by decide⟩,⟨46414, by decide⟩,⟨46415, by decide⟩,⟨46416, by decide⟩,⟨46417, by decide⟩,⟨46418, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46291 128 := by decide
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46291 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Full.Checks.Node20
