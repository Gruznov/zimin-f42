import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61339`: IDs 61339 … 61466

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61339 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61339
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61339, by decide⟩,⟨61340, by decide⟩,⟨61341, by decide⟩,⟨61342, by decide⟩,⟨61343, by decide⟩,⟨61344, by decide⟩,⟨61345, by decide⟩,⟨61346, by decide⟩,⟨61347, by decide⟩,⟨61348, by decide⟩,⟨61349, by decide⟩,⟨61350, by decide⟩,⟨61351, by decide⟩,⟨61352, by decide⟩,⟨61353, by decide⟩,⟨61354, by decide⟩]
def part1 : List (Fin 77381) := [⟨61355, by decide⟩,⟨61356, by decide⟩,⟨61357, by decide⟩,⟨61358, by decide⟩,⟨61359, by decide⟩,⟨61360, by decide⟩,⟨61361, by decide⟩,⟨61362, by decide⟩,⟨61363, by decide⟩,⟨61364, by decide⟩,⟨61365, by decide⟩,⟨61366, by decide⟩,⟨61367, by decide⟩,⟨61368, by decide⟩,⟨61369, by decide⟩,⟨61370, by decide⟩]
def part2 : List (Fin 77381) := [⟨61371, by decide⟩,⟨61372, by decide⟩,⟨61373, by decide⟩,⟨61374, by decide⟩,⟨61375, by decide⟩,⟨61376, by decide⟩,⟨61377, by decide⟩,⟨61378, by decide⟩,⟨61379, by decide⟩,⟨61380, by decide⟩,⟨61381, by decide⟩,⟨61382, by decide⟩,⟨61383, by decide⟩,⟨61384, by decide⟩,⟨61385, by decide⟩,⟨61386, by decide⟩]
def part3 : List (Fin 77381) := [⟨61387, by decide⟩,⟨61388, by decide⟩,⟨61389, by decide⟩,⟨61390, by decide⟩,⟨61391, by decide⟩,⟨61392, by decide⟩,⟨61393, by decide⟩,⟨61394, by decide⟩,⟨61395, by decide⟩,⟨61396, by decide⟩,⟨61397, by decide⟩,⟨61398, by decide⟩,⟨61399, by decide⟩,⟨61400, by decide⟩,⟨61401, by decide⟩,⟨61402, by decide⟩]
def part4 : List (Fin 77381) := [⟨61403, by decide⟩,⟨61404, by decide⟩,⟨61405, by decide⟩,⟨61406, by decide⟩,⟨61407, by decide⟩,⟨61408, by decide⟩,⟨61409, by decide⟩,⟨61410, by decide⟩,⟨61411, by decide⟩,⟨61412, by decide⟩,⟨61413, by decide⟩,⟨61414, by decide⟩,⟨61415, by decide⟩,⟨61416, by decide⟩,⟨61417, by decide⟩,⟨61418, by decide⟩]
def part5 : List (Fin 77381) := [⟨61419, by decide⟩,⟨61420, by decide⟩,⟨61421, by decide⟩,⟨61422, by decide⟩,⟨61423, by decide⟩,⟨61424, by decide⟩,⟨61425, by decide⟩,⟨61426, by decide⟩,⟨61427, by decide⟩,⟨61428, by decide⟩,⟨61429, by decide⟩,⟨61430, by decide⟩,⟨61431, by decide⟩,⟨61432, by decide⟩,⟨61433, by decide⟩,⟨61434, by decide⟩]
def part6 : List (Fin 77381) := [⟨61435, by decide⟩,⟨61436, by decide⟩,⟨61437, by decide⟩,⟨61438, by decide⟩,⟨61439, by decide⟩,⟨61440, by decide⟩,⟨61441, by decide⟩,⟨61442, by decide⟩,⟨61443, by decide⟩,⟨61444, by decide⟩,⟨61445, by decide⟩,⟨61446, by decide⟩,⟨61447, by decide⟩,⟨61448, by decide⟩,⟨61449, by decide⟩,⟨61450, by decide⟩]
def part7 : List (Fin 77381) := [⟨61451, by decide⟩,⟨61452, by decide⟩,⟨61453, by decide⟩,⟨61454, by decide⟩,⟨61455, by decide⟩,⟨61456, by decide⟩,⟨61457, by decide⟩,⟨61458, by decide⟩,⟨61459, by decide⟩,⟨61460, by decide⟩,⟨61461, by decide⟩,⟨61462, by decide⟩,⟨61463, by decide⟩,⟨61464, by decide⟩,⟨61465, by decide⟩,⟨61466, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61339 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61339 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61339
