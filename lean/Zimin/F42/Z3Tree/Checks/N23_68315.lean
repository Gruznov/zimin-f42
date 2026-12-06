import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68315`: IDs 68315 … 68442

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68315 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68315
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68315, by decide⟩,⟨68316, by decide⟩,⟨68317, by decide⟩,⟨68318, by decide⟩,⟨68319, by decide⟩,⟨68320, by decide⟩,⟨68321, by decide⟩,⟨68322, by decide⟩,⟨68323, by decide⟩,⟨68324, by decide⟩,⟨68325, by decide⟩,⟨68326, by decide⟩,⟨68327, by decide⟩,⟨68328, by decide⟩,⟨68329, by decide⟩,⟨68330, by decide⟩]
def part1 : List (Fin 77381) := [⟨68331, by decide⟩,⟨68332, by decide⟩,⟨68333, by decide⟩,⟨68334, by decide⟩,⟨68335, by decide⟩,⟨68336, by decide⟩,⟨68337, by decide⟩,⟨68338, by decide⟩,⟨68339, by decide⟩,⟨68340, by decide⟩,⟨68341, by decide⟩,⟨68342, by decide⟩,⟨68343, by decide⟩,⟨68344, by decide⟩,⟨68345, by decide⟩,⟨68346, by decide⟩]
def part2 : List (Fin 77381) := [⟨68347, by decide⟩,⟨68348, by decide⟩,⟨68349, by decide⟩,⟨68350, by decide⟩,⟨68351, by decide⟩,⟨68352, by decide⟩,⟨68353, by decide⟩,⟨68354, by decide⟩,⟨68355, by decide⟩,⟨68356, by decide⟩,⟨68357, by decide⟩,⟨68358, by decide⟩,⟨68359, by decide⟩,⟨68360, by decide⟩,⟨68361, by decide⟩,⟨68362, by decide⟩]
def part3 : List (Fin 77381) := [⟨68363, by decide⟩,⟨68364, by decide⟩,⟨68365, by decide⟩,⟨68366, by decide⟩,⟨68367, by decide⟩,⟨68368, by decide⟩,⟨68369, by decide⟩,⟨68370, by decide⟩,⟨68371, by decide⟩,⟨68372, by decide⟩,⟨68373, by decide⟩,⟨68374, by decide⟩,⟨68375, by decide⟩,⟨68376, by decide⟩,⟨68377, by decide⟩,⟨68378, by decide⟩]
def part4 : List (Fin 77381) := [⟨68379, by decide⟩,⟨68380, by decide⟩,⟨68381, by decide⟩,⟨68382, by decide⟩,⟨68383, by decide⟩,⟨68384, by decide⟩,⟨68385, by decide⟩,⟨68386, by decide⟩,⟨68387, by decide⟩,⟨68388, by decide⟩,⟨68389, by decide⟩,⟨68390, by decide⟩,⟨68391, by decide⟩,⟨68392, by decide⟩,⟨68393, by decide⟩,⟨68394, by decide⟩]
def part5 : List (Fin 77381) := [⟨68395, by decide⟩,⟨68396, by decide⟩,⟨68397, by decide⟩,⟨68398, by decide⟩,⟨68399, by decide⟩,⟨68400, by decide⟩,⟨68401, by decide⟩,⟨68402, by decide⟩,⟨68403, by decide⟩,⟨68404, by decide⟩,⟨68405, by decide⟩,⟨68406, by decide⟩,⟨68407, by decide⟩,⟨68408, by decide⟩,⟨68409, by decide⟩,⟨68410, by decide⟩]
def part6 : List (Fin 77381) := [⟨68411, by decide⟩,⟨68412, by decide⟩,⟨68413, by decide⟩,⟨68414, by decide⟩,⟨68415, by decide⟩,⟨68416, by decide⟩,⟨68417, by decide⟩,⟨68418, by decide⟩,⟨68419, by decide⟩,⟨68420, by decide⟩,⟨68421, by decide⟩,⟨68422, by decide⟩,⟨68423, by decide⟩,⟨68424, by decide⟩,⟨68425, by decide⟩,⟨68426, by decide⟩]
def part7 : List (Fin 77381) := [⟨68427, by decide⟩,⟨68428, by decide⟩,⟨68429, by decide⟩,⟨68430, by decide⟩,⟨68431, by decide⟩,⟨68432, by decide⟩,⟨68433, by decide⟩,⟨68434, by decide⟩,⟨68435, by decide⟩,⟨68436, by decide⟩,⟨68437, by decide⟩,⟨68438, by decide⟩,⟨68439, by decide⟩,⟨68440, by decide⟩,⟨68441, by decide⟩,⟨68442, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68315 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68315 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68315
