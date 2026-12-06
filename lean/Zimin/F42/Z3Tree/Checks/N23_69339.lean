import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69339`: IDs 69339 … 69466

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69339 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69339
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69339, by decide⟩,⟨69340, by decide⟩,⟨69341, by decide⟩,⟨69342, by decide⟩,⟨69343, by decide⟩,⟨69344, by decide⟩,⟨69345, by decide⟩,⟨69346, by decide⟩,⟨69347, by decide⟩,⟨69348, by decide⟩,⟨69349, by decide⟩,⟨69350, by decide⟩,⟨69351, by decide⟩,⟨69352, by decide⟩,⟨69353, by decide⟩,⟨69354, by decide⟩]
def part1 : List (Fin 77381) := [⟨69355, by decide⟩,⟨69356, by decide⟩,⟨69357, by decide⟩,⟨69358, by decide⟩,⟨69359, by decide⟩,⟨69360, by decide⟩,⟨69361, by decide⟩,⟨69362, by decide⟩,⟨69363, by decide⟩,⟨69364, by decide⟩,⟨69365, by decide⟩,⟨69366, by decide⟩,⟨69367, by decide⟩,⟨69368, by decide⟩,⟨69369, by decide⟩,⟨69370, by decide⟩]
def part2 : List (Fin 77381) := [⟨69371, by decide⟩,⟨69372, by decide⟩,⟨69373, by decide⟩,⟨69374, by decide⟩,⟨69375, by decide⟩,⟨69376, by decide⟩,⟨69377, by decide⟩,⟨69378, by decide⟩,⟨69379, by decide⟩,⟨69380, by decide⟩,⟨69381, by decide⟩,⟨69382, by decide⟩,⟨69383, by decide⟩,⟨69384, by decide⟩,⟨69385, by decide⟩,⟨69386, by decide⟩]
def part3 : List (Fin 77381) := [⟨69387, by decide⟩,⟨69388, by decide⟩,⟨69389, by decide⟩,⟨69390, by decide⟩,⟨69391, by decide⟩,⟨69392, by decide⟩,⟨69393, by decide⟩,⟨69394, by decide⟩,⟨69395, by decide⟩,⟨69396, by decide⟩,⟨69397, by decide⟩,⟨69398, by decide⟩,⟨69399, by decide⟩,⟨69400, by decide⟩,⟨69401, by decide⟩,⟨69402, by decide⟩]
def part4 : List (Fin 77381) := [⟨69403, by decide⟩,⟨69404, by decide⟩,⟨69405, by decide⟩,⟨69406, by decide⟩,⟨69407, by decide⟩,⟨69408, by decide⟩,⟨69409, by decide⟩,⟨69410, by decide⟩,⟨69411, by decide⟩,⟨69412, by decide⟩,⟨69413, by decide⟩,⟨69414, by decide⟩,⟨69415, by decide⟩,⟨69416, by decide⟩,⟨69417, by decide⟩,⟨69418, by decide⟩]
def part5 : List (Fin 77381) := [⟨69419, by decide⟩,⟨69420, by decide⟩,⟨69421, by decide⟩,⟨69422, by decide⟩,⟨69423, by decide⟩,⟨69424, by decide⟩,⟨69425, by decide⟩,⟨69426, by decide⟩,⟨69427, by decide⟩,⟨69428, by decide⟩,⟨69429, by decide⟩,⟨69430, by decide⟩,⟨69431, by decide⟩,⟨69432, by decide⟩,⟨69433, by decide⟩,⟨69434, by decide⟩]
def part6 : List (Fin 77381) := [⟨69435, by decide⟩,⟨69436, by decide⟩,⟨69437, by decide⟩,⟨69438, by decide⟩,⟨69439, by decide⟩,⟨69440, by decide⟩,⟨69441, by decide⟩,⟨69442, by decide⟩,⟨69443, by decide⟩,⟨69444, by decide⟩,⟨69445, by decide⟩,⟨69446, by decide⟩,⟨69447, by decide⟩,⟨69448, by decide⟩,⟨69449, by decide⟩,⟨69450, by decide⟩]
def part7 : List (Fin 77381) := [⟨69451, by decide⟩,⟨69452, by decide⟩,⟨69453, by decide⟩,⟨69454, by decide⟩,⟨69455, by decide⟩,⟨69456, by decide⟩,⟨69457, by decide⟩,⟨69458, by decide⟩,⟨69459, by decide⟩,⟨69460, by decide⟩,⟨69461, by decide⟩,⟨69462, by decide⟩,⟨69463, by decide⟩,⟨69464, by decide⟩,⟨69465, by decide⟩,⟨69466, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69339 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69339 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69339
