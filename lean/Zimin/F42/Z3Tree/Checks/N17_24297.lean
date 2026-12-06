import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24297`: IDs 24297 … 24424

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24297 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24297
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24297, by decide⟩,⟨24298, by decide⟩,⟨24299, by decide⟩,⟨24300, by decide⟩,⟨24301, by decide⟩,⟨24302, by decide⟩,⟨24303, by decide⟩,⟨24304, by decide⟩,⟨24305, by decide⟩,⟨24306, by decide⟩,⟨24307, by decide⟩,⟨24308, by decide⟩,⟨24309, by decide⟩,⟨24310, by decide⟩,⟨24311, by decide⟩,⟨24312, by decide⟩]
def part1 : List (Fin 77381) := [⟨24313, by decide⟩,⟨24314, by decide⟩,⟨24315, by decide⟩,⟨24316, by decide⟩,⟨24317, by decide⟩,⟨24318, by decide⟩,⟨24319, by decide⟩,⟨24320, by decide⟩,⟨24321, by decide⟩,⟨24322, by decide⟩,⟨24323, by decide⟩,⟨24324, by decide⟩,⟨24325, by decide⟩,⟨24326, by decide⟩,⟨24327, by decide⟩,⟨24328, by decide⟩]
def part2 : List (Fin 77381) := [⟨24329, by decide⟩,⟨24330, by decide⟩,⟨24331, by decide⟩,⟨24332, by decide⟩,⟨24333, by decide⟩,⟨24334, by decide⟩,⟨24335, by decide⟩,⟨24336, by decide⟩,⟨24337, by decide⟩,⟨24338, by decide⟩,⟨24339, by decide⟩,⟨24340, by decide⟩,⟨24341, by decide⟩,⟨24342, by decide⟩,⟨24343, by decide⟩,⟨24344, by decide⟩]
def part3 : List (Fin 77381) := [⟨24345, by decide⟩,⟨24346, by decide⟩,⟨24347, by decide⟩,⟨24348, by decide⟩,⟨24349, by decide⟩,⟨24350, by decide⟩,⟨24351, by decide⟩,⟨24352, by decide⟩,⟨24353, by decide⟩,⟨24354, by decide⟩,⟨24355, by decide⟩,⟨24356, by decide⟩,⟨24357, by decide⟩,⟨24358, by decide⟩,⟨24359, by decide⟩,⟨24360, by decide⟩]
def part4 : List (Fin 77381) := [⟨24361, by decide⟩,⟨24362, by decide⟩,⟨24363, by decide⟩,⟨24364, by decide⟩,⟨24365, by decide⟩,⟨24366, by decide⟩,⟨24367, by decide⟩,⟨24368, by decide⟩,⟨24369, by decide⟩,⟨24370, by decide⟩,⟨24371, by decide⟩,⟨24372, by decide⟩,⟨24373, by decide⟩,⟨24374, by decide⟩,⟨24375, by decide⟩,⟨24376, by decide⟩]
def part5 : List (Fin 77381) := [⟨24377, by decide⟩,⟨24378, by decide⟩,⟨24379, by decide⟩,⟨24380, by decide⟩,⟨24381, by decide⟩,⟨24382, by decide⟩,⟨24383, by decide⟩,⟨24384, by decide⟩,⟨24385, by decide⟩,⟨24386, by decide⟩,⟨24387, by decide⟩,⟨24388, by decide⟩,⟨24389, by decide⟩,⟨24390, by decide⟩,⟨24391, by decide⟩,⟨24392, by decide⟩]
def part6 : List (Fin 77381) := [⟨24393, by decide⟩,⟨24394, by decide⟩,⟨24395, by decide⟩,⟨24396, by decide⟩,⟨24397, by decide⟩,⟨24398, by decide⟩,⟨24399, by decide⟩,⟨24400, by decide⟩,⟨24401, by decide⟩,⟨24402, by decide⟩,⟨24403, by decide⟩,⟨24404, by decide⟩,⟨24405, by decide⟩,⟨24406, by decide⟩,⟨24407, by decide⟩,⟨24408, by decide⟩]
def part7 : List (Fin 77381) := [⟨24409, by decide⟩,⟨24410, by decide⟩,⟨24411, by decide⟩,⟨24412, by decide⟩,⟨24413, by decide⟩,⟨24414, by decide⟩,⟨24415, by decide⟩,⟨24416, by decide⟩,⟨24417, by decide⟩,⟨24418, by decide⟩,⟨24419, by decide⟩,⟨24420, by decide⟩,⟨24421, by decide⟩,⟨24422, by decide⟩,⟨24423, by decide⟩,⟨24424, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24297 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24297 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24297
