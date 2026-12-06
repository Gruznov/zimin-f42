import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38307`: IDs 38307 … 38434

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38307 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38307
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38307, by decide⟩,⟨38308, by decide⟩,⟨38309, by decide⟩,⟨38310, by decide⟩,⟨38311, by decide⟩,⟨38312, by decide⟩,⟨38313, by decide⟩,⟨38314, by decide⟩,⟨38315, by decide⟩,⟨38316, by decide⟩,⟨38317, by decide⟩,⟨38318, by decide⟩,⟨38319, by decide⟩,⟨38320, by decide⟩,⟨38321, by decide⟩,⟨38322, by decide⟩]
def part1 : List (Fin 77381) := [⟨38323, by decide⟩,⟨38324, by decide⟩,⟨38325, by decide⟩,⟨38326, by decide⟩,⟨38327, by decide⟩,⟨38328, by decide⟩,⟨38329, by decide⟩,⟨38330, by decide⟩,⟨38331, by decide⟩,⟨38332, by decide⟩,⟨38333, by decide⟩,⟨38334, by decide⟩,⟨38335, by decide⟩,⟨38336, by decide⟩,⟨38337, by decide⟩,⟨38338, by decide⟩]
def part2 : List (Fin 77381) := [⟨38339, by decide⟩,⟨38340, by decide⟩,⟨38341, by decide⟩,⟨38342, by decide⟩,⟨38343, by decide⟩,⟨38344, by decide⟩,⟨38345, by decide⟩,⟨38346, by decide⟩,⟨38347, by decide⟩,⟨38348, by decide⟩,⟨38349, by decide⟩,⟨38350, by decide⟩,⟨38351, by decide⟩,⟨38352, by decide⟩,⟨38353, by decide⟩,⟨38354, by decide⟩]
def part3 : List (Fin 77381) := [⟨38355, by decide⟩,⟨38356, by decide⟩,⟨38357, by decide⟩,⟨38358, by decide⟩,⟨38359, by decide⟩,⟨38360, by decide⟩,⟨38361, by decide⟩,⟨38362, by decide⟩,⟨38363, by decide⟩,⟨38364, by decide⟩,⟨38365, by decide⟩,⟨38366, by decide⟩,⟨38367, by decide⟩,⟨38368, by decide⟩,⟨38369, by decide⟩,⟨38370, by decide⟩]
def part4 : List (Fin 77381) := [⟨38371, by decide⟩,⟨38372, by decide⟩,⟨38373, by decide⟩,⟨38374, by decide⟩,⟨38375, by decide⟩,⟨38376, by decide⟩,⟨38377, by decide⟩,⟨38378, by decide⟩,⟨38379, by decide⟩,⟨38380, by decide⟩,⟨38381, by decide⟩,⟨38382, by decide⟩,⟨38383, by decide⟩,⟨38384, by decide⟩,⟨38385, by decide⟩,⟨38386, by decide⟩]
def part5 : List (Fin 77381) := [⟨38387, by decide⟩,⟨38388, by decide⟩,⟨38389, by decide⟩,⟨38390, by decide⟩,⟨38391, by decide⟩,⟨38392, by decide⟩,⟨38393, by decide⟩,⟨38394, by decide⟩,⟨38395, by decide⟩,⟨38396, by decide⟩,⟨38397, by decide⟩,⟨38398, by decide⟩,⟨38399, by decide⟩,⟨38400, by decide⟩,⟨38401, by decide⟩,⟨38402, by decide⟩]
def part6 : List (Fin 77381) := [⟨38403, by decide⟩,⟨38404, by decide⟩,⟨38405, by decide⟩,⟨38406, by decide⟩,⟨38407, by decide⟩,⟨38408, by decide⟩,⟨38409, by decide⟩,⟨38410, by decide⟩,⟨38411, by decide⟩,⟨38412, by decide⟩,⟨38413, by decide⟩,⟨38414, by decide⟩,⟨38415, by decide⟩,⟨38416, by decide⟩,⟨38417, by decide⟩,⟨38418, by decide⟩]
def part7 : List (Fin 77381) := [⟨38419, by decide⟩,⟨38420, by decide⟩,⟨38421, by decide⟩,⟨38422, by decide⟩,⟨38423, by decide⟩,⟨38424, by decide⟩,⟨38425, by decide⟩,⟨38426, by decide⟩,⟨38427, by decide⟩,⟨38428, by decide⟩,⟨38429, by decide⟩,⟨38430, by decide⟩,⟨38431, by decide⟩,⟨38432, by decide⟩,⟨38433, by decide⟩,⟨38434, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38307 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38307 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38307
