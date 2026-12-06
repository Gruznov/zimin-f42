import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39331`: IDs 39331 … 39458

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39331 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39331
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39331, by decide⟩,⟨39332, by decide⟩,⟨39333, by decide⟩,⟨39334, by decide⟩,⟨39335, by decide⟩,⟨39336, by decide⟩,⟨39337, by decide⟩,⟨39338, by decide⟩,⟨39339, by decide⟩,⟨39340, by decide⟩,⟨39341, by decide⟩,⟨39342, by decide⟩,⟨39343, by decide⟩,⟨39344, by decide⟩,⟨39345, by decide⟩,⟨39346, by decide⟩]
def part1 : List (Fin 77381) := [⟨39347, by decide⟩,⟨39348, by decide⟩,⟨39349, by decide⟩,⟨39350, by decide⟩,⟨39351, by decide⟩,⟨39352, by decide⟩,⟨39353, by decide⟩,⟨39354, by decide⟩,⟨39355, by decide⟩,⟨39356, by decide⟩,⟨39357, by decide⟩,⟨39358, by decide⟩,⟨39359, by decide⟩,⟨39360, by decide⟩,⟨39361, by decide⟩,⟨39362, by decide⟩]
def part2 : List (Fin 77381) := [⟨39363, by decide⟩,⟨39364, by decide⟩,⟨39365, by decide⟩,⟨39366, by decide⟩,⟨39367, by decide⟩,⟨39368, by decide⟩,⟨39369, by decide⟩,⟨39370, by decide⟩,⟨39371, by decide⟩,⟨39372, by decide⟩,⟨39373, by decide⟩,⟨39374, by decide⟩,⟨39375, by decide⟩,⟨39376, by decide⟩,⟨39377, by decide⟩,⟨39378, by decide⟩]
def part3 : List (Fin 77381) := [⟨39379, by decide⟩,⟨39380, by decide⟩,⟨39381, by decide⟩,⟨39382, by decide⟩,⟨39383, by decide⟩,⟨39384, by decide⟩,⟨39385, by decide⟩,⟨39386, by decide⟩,⟨39387, by decide⟩,⟨39388, by decide⟩,⟨39389, by decide⟩,⟨39390, by decide⟩,⟨39391, by decide⟩,⟨39392, by decide⟩,⟨39393, by decide⟩,⟨39394, by decide⟩]
def part4 : List (Fin 77381) := [⟨39395, by decide⟩,⟨39396, by decide⟩,⟨39397, by decide⟩,⟨39398, by decide⟩,⟨39399, by decide⟩,⟨39400, by decide⟩,⟨39401, by decide⟩,⟨39402, by decide⟩,⟨39403, by decide⟩,⟨39404, by decide⟩,⟨39405, by decide⟩,⟨39406, by decide⟩,⟨39407, by decide⟩,⟨39408, by decide⟩,⟨39409, by decide⟩,⟨39410, by decide⟩]
def part5 : List (Fin 77381) := [⟨39411, by decide⟩,⟨39412, by decide⟩,⟨39413, by decide⟩,⟨39414, by decide⟩,⟨39415, by decide⟩,⟨39416, by decide⟩,⟨39417, by decide⟩,⟨39418, by decide⟩,⟨39419, by decide⟩,⟨39420, by decide⟩,⟨39421, by decide⟩,⟨39422, by decide⟩,⟨39423, by decide⟩,⟨39424, by decide⟩,⟨39425, by decide⟩,⟨39426, by decide⟩]
def part6 : List (Fin 77381) := [⟨39427, by decide⟩,⟨39428, by decide⟩,⟨39429, by decide⟩,⟨39430, by decide⟩,⟨39431, by decide⟩,⟨39432, by decide⟩,⟨39433, by decide⟩,⟨39434, by decide⟩,⟨39435, by decide⟩,⟨39436, by decide⟩,⟨39437, by decide⟩,⟨39438, by decide⟩,⟨39439, by decide⟩,⟨39440, by decide⟩,⟨39441, by decide⟩,⟨39442, by decide⟩]
def part7 : List (Fin 77381) := [⟨39443, by decide⟩,⟨39444, by decide⟩,⟨39445, by decide⟩,⟨39446, by decide⟩,⟨39447, by decide⟩,⟨39448, by decide⟩,⟨39449, by decide⟩,⟨39450, by decide⟩,⟨39451, by decide⟩,⟨39452, by decide⟩,⟨39453, by decide⟩,⟨39454, by decide⟩,⟨39455, by decide⟩,⟨39456, by decide⟩,⟨39457, by decide⟩,⟨39458, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39331 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39331 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39331
