import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36321`: IDs 36321 … 36448

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36321 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36321
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36321, by decide⟩,⟨36322, by decide⟩,⟨36323, by decide⟩,⟨36324, by decide⟩,⟨36325, by decide⟩,⟨36326, by decide⟩,⟨36327, by decide⟩,⟨36328, by decide⟩,⟨36329, by decide⟩,⟨36330, by decide⟩,⟨36331, by decide⟩,⟨36332, by decide⟩,⟨36333, by decide⟩,⟨36334, by decide⟩,⟨36335, by decide⟩,⟨36336, by decide⟩]
def part1 : List (Fin 77381) := [⟨36337, by decide⟩,⟨36338, by decide⟩,⟨36339, by decide⟩,⟨36340, by decide⟩,⟨36341, by decide⟩,⟨36342, by decide⟩,⟨36343, by decide⟩,⟨36344, by decide⟩,⟨36345, by decide⟩,⟨36346, by decide⟩,⟨36347, by decide⟩,⟨36348, by decide⟩,⟨36349, by decide⟩,⟨36350, by decide⟩,⟨36351, by decide⟩,⟨36352, by decide⟩]
def part2 : List (Fin 77381) := [⟨36353, by decide⟩,⟨36354, by decide⟩,⟨36355, by decide⟩,⟨36356, by decide⟩,⟨36357, by decide⟩,⟨36358, by decide⟩,⟨36359, by decide⟩,⟨36360, by decide⟩,⟨36361, by decide⟩,⟨36362, by decide⟩,⟨36363, by decide⟩,⟨36364, by decide⟩,⟨36365, by decide⟩,⟨36366, by decide⟩,⟨36367, by decide⟩,⟨36368, by decide⟩]
def part3 : List (Fin 77381) := [⟨36369, by decide⟩,⟨36370, by decide⟩,⟨36371, by decide⟩,⟨36372, by decide⟩,⟨36373, by decide⟩,⟨36374, by decide⟩,⟨36375, by decide⟩,⟨36376, by decide⟩,⟨36377, by decide⟩,⟨36378, by decide⟩,⟨36379, by decide⟩,⟨36380, by decide⟩,⟨36381, by decide⟩,⟨36382, by decide⟩,⟨36383, by decide⟩,⟨36384, by decide⟩]
def part4 : List (Fin 77381) := [⟨36385, by decide⟩,⟨36386, by decide⟩,⟨36387, by decide⟩,⟨36388, by decide⟩,⟨36389, by decide⟩,⟨36390, by decide⟩,⟨36391, by decide⟩,⟨36392, by decide⟩,⟨36393, by decide⟩,⟨36394, by decide⟩,⟨36395, by decide⟩,⟨36396, by decide⟩,⟨36397, by decide⟩,⟨36398, by decide⟩,⟨36399, by decide⟩,⟨36400, by decide⟩]
def part5 : List (Fin 77381) := [⟨36401, by decide⟩,⟨36402, by decide⟩,⟨36403, by decide⟩,⟨36404, by decide⟩,⟨36405, by decide⟩,⟨36406, by decide⟩,⟨36407, by decide⟩,⟨36408, by decide⟩,⟨36409, by decide⟩,⟨36410, by decide⟩,⟨36411, by decide⟩,⟨36412, by decide⟩,⟨36413, by decide⟩,⟨36414, by decide⟩,⟨36415, by decide⟩,⟨36416, by decide⟩]
def part6 : List (Fin 77381) := [⟨36417, by decide⟩,⟨36418, by decide⟩,⟨36419, by decide⟩,⟨36420, by decide⟩,⟨36421, by decide⟩,⟨36422, by decide⟩,⟨36423, by decide⟩,⟨36424, by decide⟩,⟨36425, by decide⟩,⟨36426, by decide⟩,⟨36427, by decide⟩,⟨36428, by decide⟩,⟨36429, by decide⟩,⟨36430, by decide⟩,⟨36431, by decide⟩,⟨36432, by decide⟩]
def part7 : List (Fin 77381) := [⟨36433, by decide⟩,⟨36434, by decide⟩,⟨36435, by decide⟩,⟨36436, by decide⟩,⟨36437, by decide⟩,⟨36438, by decide⟩,⟨36439, by decide⟩,⟨36440, by decide⟩,⟨36441, by decide⟩,⟨36442, by decide⟩,⟨36443, by decide⟩,⟨36444, by decide⟩,⟨36445, by decide⟩,⟨36446, by decide⟩,⟨36447, by decide⟩,⟨36448, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36321 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36321 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36321
