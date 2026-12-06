import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30305`: IDs 30305 … 30432

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30305 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30305
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30305, by decide⟩,⟨30306, by decide⟩,⟨30307, by decide⟩,⟨30308, by decide⟩,⟨30309, by decide⟩,⟨30310, by decide⟩,⟨30311, by decide⟩,⟨30312, by decide⟩,⟨30313, by decide⟩,⟨30314, by decide⟩,⟨30315, by decide⟩,⟨30316, by decide⟩,⟨30317, by decide⟩,⟨30318, by decide⟩,⟨30319, by decide⟩,⟨30320, by decide⟩]
def part1 : List (Fin 77381) := [⟨30321, by decide⟩,⟨30322, by decide⟩,⟨30323, by decide⟩,⟨30324, by decide⟩,⟨30325, by decide⟩,⟨30326, by decide⟩,⟨30327, by decide⟩,⟨30328, by decide⟩,⟨30329, by decide⟩,⟨30330, by decide⟩,⟨30331, by decide⟩,⟨30332, by decide⟩,⟨30333, by decide⟩,⟨30334, by decide⟩,⟨30335, by decide⟩,⟨30336, by decide⟩]
def part2 : List (Fin 77381) := [⟨30337, by decide⟩,⟨30338, by decide⟩,⟨30339, by decide⟩,⟨30340, by decide⟩,⟨30341, by decide⟩,⟨30342, by decide⟩,⟨30343, by decide⟩,⟨30344, by decide⟩,⟨30345, by decide⟩,⟨30346, by decide⟩,⟨30347, by decide⟩,⟨30348, by decide⟩,⟨30349, by decide⟩,⟨30350, by decide⟩,⟨30351, by decide⟩,⟨30352, by decide⟩]
def part3 : List (Fin 77381) := [⟨30353, by decide⟩,⟨30354, by decide⟩,⟨30355, by decide⟩,⟨30356, by decide⟩,⟨30357, by decide⟩,⟨30358, by decide⟩,⟨30359, by decide⟩,⟨30360, by decide⟩,⟨30361, by decide⟩,⟨30362, by decide⟩,⟨30363, by decide⟩,⟨30364, by decide⟩,⟨30365, by decide⟩,⟨30366, by decide⟩,⟨30367, by decide⟩,⟨30368, by decide⟩]
def part4 : List (Fin 77381) := [⟨30369, by decide⟩,⟨30370, by decide⟩,⟨30371, by decide⟩,⟨30372, by decide⟩,⟨30373, by decide⟩,⟨30374, by decide⟩,⟨30375, by decide⟩,⟨30376, by decide⟩,⟨30377, by decide⟩,⟨30378, by decide⟩,⟨30379, by decide⟩,⟨30380, by decide⟩,⟨30381, by decide⟩,⟨30382, by decide⟩,⟨30383, by decide⟩,⟨30384, by decide⟩]
def part5 : List (Fin 77381) := [⟨30385, by decide⟩,⟨30386, by decide⟩,⟨30387, by decide⟩,⟨30388, by decide⟩,⟨30389, by decide⟩,⟨30390, by decide⟩,⟨30391, by decide⟩,⟨30392, by decide⟩,⟨30393, by decide⟩,⟨30394, by decide⟩,⟨30395, by decide⟩,⟨30396, by decide⟩,⟨30397, by decide⟩,⟨30398, by decide⟩,⟨30399, by decide⟩,⟨30400, by decide⟩]
def part6 : List (Fin 77381) := [⟨30401, by decide⟩,⟨30402, by decide⟩,⟨30403, by decide⟩,⟨30404, by decide⟩,⟨30405, by decide⟩,⟨30406, by decide⟩,⟨30407, by decide⟩,⟨30408, by decide⟩,⟨30409, by decide⟩,⟨30410, by decide⟩,⟨30411, by decide⟩,⟨30412, by decide⟩,⟨30413, by decide⟩,⟨30414, by decide⟩,⟨30415, by decide⟩,⟨30416, by decide⟩]
def part7 : List (Fin 77381) := [⟨30417, by decide⟩,⟨30418, by decide⟩,⟨30419, by decide⟩,⟨30420, by decide⟩,⟨30421, by decide⟩,⟨30422, by decide⟩,⟨30423, by decide⟩,⟨30424, by decide⟩,⟨30425, by decide⟩,⟨30426, by decide⟩,⟨30427, by decide⟩,⟨30428, by decide⟩,⟨30429, by decide⟩,⟨30430, by decide⟩,⟨30431, by decide⟩,⟨30432, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30305 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30305 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30305
