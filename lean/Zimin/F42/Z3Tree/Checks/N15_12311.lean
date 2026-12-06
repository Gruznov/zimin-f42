import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12311`: IDs 12311 … 12438

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12311 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12311
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12311, by decide⟩,⟨12312, by decide⟩,⟨12313, by decide⟩,⟨12314, by decide⟩,⟨12315, by decide⟩,⟨12316, by decide⟩,⟨12317, by decide⟩,⟨12318, by decide⟩,⟨12319, by decide⟩,⟨12320, by decide⟩,⟨12321, by decide⟩,⟨12322, by decide⟩,⟨12323, by decide⟩,⟨12324, by decide⟩,⟨12325, by decide⟩,⟨12326, by decide⟩]
def part1 : List (Fin 77381) := [⟨12327, by decide⟩,⟨12328, by decide⟩,⟨12329, by decide⟩,⟨12330, by decide⟩,⟨12331, by decide⟩,⟨12332, by decide⟩,⟨12333, by decide⟩,⟨12334, by decide⟩,⟨12335, by decide⟩,⟨12336, by decide⟩,⟨12337, by decide⟩,⟨12338, by decide⟩,⟨12339, by decide⟩,⟨12340, by decide⟩,⟨12341, by decide⟩,⟨12342, by decide⟩]
def part2 : List (Fin 77381) := [⟨12343, by decide⟩,⟨12344, by decide⟩,⟨12345, by decide⟩,⟨12346, by decide⟩,⟨12347, by decide⟩,⟨12348, by decide⟩,⟨12349, by decide⟩,⟨12350, by decide⟩,⟨12351, by decide⟩,⟨12352, by decide⟩,⟨12353, by decide⟩,⟨12354, by decide⟩,⟨12355, by decide⟩,⟨12356, by decide⟩,⟨12357, by decide⟩,⟨12358, by decide⟩]
def part3 : List (Fin 77381) := [⟨12359, by decide⟩,⟨12360, by decide⟩,⟨12361, by decide⟩,⟨12362, by decide⟩,⟨12363, by decide⟩,⟨12364, by decide⟩,⟨12365, by decide⟩,⟨12366, by decide⟩,⟨12367, by decide⟩,⟨12368, by decide⟩,⟨12369, by decide⟩,⟨12370, by decide⟩,⟨12371, by decide⟩,⟨12372, by decide⟩,⟨12373, by decide⟩,⟨12374, by decide⟩]
def part4 : List (Fin 77381) := [⟨12375, by decide⟩,⟨12376, by decide⟩,⟨12377, by decide⟩,⟨12378, by decide⟩,⟨12379, by decide⟩,⟨12380, by decide⟩,⟨12381, by decide⟩,⟨12382, by decide⟩,⟨12383, by decide⟩,⟨12384, by decide⟩,⟨12385, by decide⟩,⟨12386, by decide⟩,⟨12387, by decide⟩,⟨12388, by decide⟩,⟨12389, by decide⟩,⟨12390, by decide⟩]
def part5 : List (Fin 77381) := [⟨12391, by decide⟩,⟨12392, by decide⟩,⟨12393, by decide⟩,⟨12394, by decide⟩,⟨12395, by decide⟩,⟨12396, by decide⟩,⟨12397, by decide⟩,⟨12398, by decide⟩,⟨12399, by decide⟩,⟨12400, by decide⟩,⟨12401, by decide⟩,⟨12402, by decide⟩,⟨12403, by decide⟩,⟨12404, by decide⟩,⟨12405, by decide⟩,⟨12406, by decide⟩]
def part6 : List (Fin 77381) := [⟨12407, by decide⟩,⟨12408, by decide⟩,⟨12409, by decide⟩,⟨12410, by decide⟩,⟨12411, by decide⟩,⟨12412, by decide⟩,⟨12413, by decide⟩,⟨12414, by decide⟩,⟨12415, by decide⟩,⟨12416, by decide⟩,⟨12417, by decide⟩,⟨12418, by decide⟩,⟨12419, by decide⟩,⟨12420, by decide⟩,⟨12421, by decide⟩,⟨12422, by decide⟩]
def part7 : List (Fin 77381) := [⟨12423, by decide⟩,⟨12424, by decide⟩,⟨12425, by decide⟩,⟨12426, by decide⟩,⟨12427, by decide⟩,⟨12428, by decide⟩,⟨12429, by decide⟩,⟨12430, by decide⟩,⟨12431, by decide⟩,⟨12432, by decide⟩,⟨12433, by decide⟩,⟨12434, by decide⟩,⟨12435, by decide⟩,⟨12436, by decide⟩,⟨12437, by decide⟩,⟨12438, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12311 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12311 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12311
