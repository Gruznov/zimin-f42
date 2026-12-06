import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28265`: IDs 28265 … 28392

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28265 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28265
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28265, by decide⟩,⟨28266, by decide⟩,⟨28267, by decide⟩,⟨28268, by decide⟩,⟨28269, by decide⟩,⟨28270, by decide⟩,⟨28271, by decide⟩,⟨28272, by decide⟩,⟨28273, by decide⟩,⟨28274, by decide⟩,⟨28275, by decide⟩,⟨28276, by decide⟩,⟨28277, by decide⟩,⟨28278, by decide⟩,⟨28279, by decide⟩,⟨28280, by decide⟩]
def part1 : List (Fin 77381) := [⟨28281, by decide⟩,⟨28282, by decide⟩,⟨28283, by decide⟩,⟨28284, by decide⟩,⟨28285, by decide⟩,⟨28286, by decide⟩,⟨28287, by decide⟩,⟨28288, by decide⟩,⟨28289, by decide⟩,⟨28290, by decide⟩,⟨28291, by decide⟩,⟨28292, by decide⟩,⟨28293, by decide⟩,⟨28294, by decide⟩,⟨28295, by decide⟩,⟨28296, by decide⟩]
def part2 : List (Fin 77381) := [⟨28297, by decide⟩,⟨28298, by decide⟩,⟨28299, by decide⟩,⟨28300, by decide⟩,⟨28301, by decide⟩,⟨28302, by decide⟩,⟨28303, by decide⟩,⟨28304, by decide⟩,⟨28305, by decide⟩,⟨28306, by decide⟩,⟨28307, by decide⟩,⟨28308, by decide⟩,⟨28309, by decide⟩,⟨28310, by decide⟩,⟨28311, by decide⟩,⟨28312, by decide⟩]
def part3 : List (Fin 77381) := [⟨28313, by decide⟩,⟨28314, by decide⟩,⟨28315, by decide⟩,⟨28316, by decide⟩,⟨28317, by decide⟩,⟨28318, by decide⟩,⟨28319, by decide⟩,⟨28320, by decide⟩,⟨28321, by decide⟩,⟨28322, by decide⟩,⟨28323, by decide⟩,⟨28324, by decide⟩,⟨28325, by decide⟩,⟨28326, by decide⟩,⟨28327, by decide⟩,⟨28328, by decide⟩]
def part4 : List (Fin 77381) := [⟨28329, by decide⟩,⟨28330, by decide⟩,⟨28331, by decide⟩,⟨28332, by decide⟩,⟨28333, by decide⟩,⟨28334, by decide⟩,⟨28335, by decide⟩,⟨28336, by decide⟩,⟨28337, by decide⟩,⟨28338, by decide⟩,⟨28339, by decide⟩,⟨28340, by decide⟩,⟨28341, by decide⟩,⟨28342, by decide⟩,⟨28343, by decide⟩,⟨28344, by decide⟩]
def part5 : List (Fin 77381) := [⟨28345, by decide⟩,⟨28346, by decide⟩,⟨28347, by decide⟩,⟨28348, by decide⟩,⟨28349, by decide⟩,⟨28350, by decide⟩,⟨28351, by decide⟩,⟨28352, by decide⟩,⟨28353, by decide⟩,⟨28354, by decide⟩,⟨28355, by decide⟩,⟨28356, by decide⟩,⟨28357, by decide⟩,⟨28358, by decide⟩,⟨28359, by decide⟩,⟨28360, by decide⟩]
def part6 : List (Fin 77381) := [⟨28361, by decide⟩,⟨28362, by decide⟩,⟨28363, by decide⟩,⟨28364, by decide⟩,⟨28365, by decide⟩,⟨28366, by decide⟩,⟨28367, by decide⟩,⟨28368, by decide⟩,⟨28369, by decide⟩,⟨28370, by decide⟩,⟨28371, by decide⟩,⟨28372, by decide⟩,⟨28373, by decide⟩,⟨28374, by decide⟩,⟨28375, by decide⟩,⟨28376, by decide⟩]
def part7 : List (Fin 77381) := [⟨28377, by decide⟩,⟨28378, by decide⟩,⟨28379, by decide⟩,⟨28380, by decide⟩,⟨28381, by decide⟩,⟨28382, by decide⟩,⟨28383, by decide⟩,⟨28384, by decide⟩,⟨28385, by decide⟩,⟨28386, by decide⟩,⟨28387, by decide⟩,⟨28388, by decide⟩,⟨28389, by decide⟩,⟨28390, by decide⟩,⟨28391, by decide⟩,⟨28392, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28265 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28265 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28265
