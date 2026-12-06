import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74311`: IDs 74311 … 74438

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74311 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74311
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74311, by decide⟩,⟨74312, by decide⟩,⟨74313, by decide⟩,⟨74314, by decide⟩,⟨74315, by decide⟩,⟨74316, by decide⟩,⟨74317, by decide⟩,⟨74318, by decide⟩,⟨74319, by decide⟩,⟨74320, by decide⟩,⟨74321, by decide⟩,⟨74322, by decide⟩,⟨74323, by decide⟩,⟨74324, by decide⟩,⟨74325, by decide⟩,⟨74326, by decide⟩]
def part1 : List (Fin 77381) := [⟨74327, by decide⟩,⟨74328, by decide⟩,⟨74329, by decide⟩,⟨74330, by decide⟩,⟨74331, by decide⟩,⟨74332, by decide⟩,⟨74333, by decide⟩,⟨74334, by decide⟩,⟨74335, by decide⟩,⟨74336, by decide⟩,⟨74337, by decide⟩,⟨74338, by decide⟩,⟨74339, by decide⟩,⟨74340, by decide⟩,⟨74341, by decide⟩,⟨74342, by decide⟩]
def part2 : List (Fin 77381) := [⟨74343, by decide⟩,⟨74344, by decide⟩,⟨74345, by decide⟩,⟨74346, by decide⟩,⟨74347, by decide⟩,⟨74348, by decide⟩,⟨74349, by decide⟩,⟨74350, by decide⟩,⟨74351, by decide⟩,⟨74352, by decide⟩,⟨74353, by decide⟩,⟨74354, by decide⟩,⟨74355, by decide⟩,⟨74356, by decide⟩,⟨74357, by decide⟩,⟨74358, by decide⟩]
def part3 : List (Fin 77381) := [⟨74359, by decide⟩,⟨74360, by decide⟩,⟨74361, by decide⟩,⟨74362, by decide⟩,⟨74363, by decide⟩,⟨74364, by decide⟩,⟨74365, by decide⟩,⟨74366, by decide⟩,⟨74367, by decide⟩,⟨74368, by decide⟩,⟨74369, by decide⟩,⟨74370, by decide⟩,⟨74371, by decide⟩,⟨74372, by decide⟩,⟨74373, by decide⟩,⟨74374, by decide⟩]
def part4 : List (Fin 77381) := [⟨74375, by decide⟩,⟨74376, by decide⟩,⟨74377, by decide⟩,⟨74378, by decide⟩,⟨74379, by decide⟩,⟨74380, by decide⟩,⟨74381, by decide⟩,⟨74382, by decide⟩,⟨74383, by decide⟩,⟨74384, by decide⟩,⟨74385, by decide⟩,⟨74386, by decide⟩,⟨74387, by decide⟩,⟨74388, by decide⟩,⟨74389, by decide⟩,⟨74390, by decide⟩]
def part5 : List (Fin 77381) := [⟨74391, by decide⟩,⟨74392, by decide⟩,⟨74393, by decide⟩,⟨74394, by decide⟩,⟨74395, by decide⟩,⟨74396, by decide⟩,⟨74397, by decide⟩,⟨74398, by decide⟩,⟨74399, by decide⟩,⟨74400, by decide⟩,⟨74401, by decide⟩,⟨74402, by decide⟩,⟨74403, by decide⟩,⟨74404, by decide⟩,⟨74405, by decide⟩,⟨74406, by decide⟩]
def part6 : List (Fin 77381) := [⟨74407, by decide⟩,⟨74408, by decide⟩,⟨74409, by decide⟩,⟨74410, by decide⟩,⟨74411, by decide⟩,⟨74412, by decide⟩,⟨74413, by decide⟩,⟨74414, by decide⟩,⟨74415, by decide⟩,⟨74416, by decide⟩,⟨74417, by decide⟩,⟨74418, by decide⟩,⟨74419, by decide⟩,⟨74420, by decide⟩,⟨74421, by decide⟩,⟨74422, by decide⟩]
def part7 : List (Fin 77381) := [⟨74423, by decide⟩,⟨74424, by decide⟩,⟨74425, by decide⟩,⟨74426, by decide⟩,⟨74427, by decide⟩,⟨74428, by decide⟩,⟨74429, by decide⟩,⟨74430, by decide⟩,⟨74431, by decide⟩,⟨74432, by decide⟩,⟨74433, by decide⟩,⟨74434, by decide⟩,⟨74435, by decide⟩,⟨74436, by decide⟩,⟨74437, by decide⟩,⟨74438, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74311 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74311 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74311
