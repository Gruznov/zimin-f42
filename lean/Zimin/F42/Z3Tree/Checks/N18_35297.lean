import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35297`: IDs 35297 … 35424

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35297 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35297
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35297, by decide⟩,⟨35298, by decide⟩,⟨35299, by decide⟩,⟨35300, by decide⟩,⟨35301, by decide⟩,⟨35302, by decide⟩,⟨35303, by decide⟩,⟨35304, by decide⟩,⟨35305, by decide⟩,⟨35306, by decide⟩,⟨35307, by decide⟩,⟨35308, by decide⟩,⟨35309, by decide⟩,⟨35310, by decide⟩,⟨35311, by decide⟩,⟨35312, by decide⟩]
def part1 : List (Fin 77381) := [⟨35313, by decide⟩,⟨35314, by decide⟩,⟨35315, by decide⟩,⟨35316, by decide⟩,⟨35317, by decide⟩,⟨35318, by decide⟩,⟨35319, by decide⟩,⟨35320, by decide⟩,⟨35321, by decide⟩,⟨35322, by decide⟩,⟨35323, by decide⟩,⟨35324, by decide⟩,⟨35325, by decide⟩,⟨35326, by decide⟩,⟨35327, by decide⟩,⟨35328, by decide⟩]
def part2 : List (Fin 77381) := [⟨35329, by decide⟩,⟨35330, by decide⟩,⟨35331, by decide⟩,⟨35332, by decide⟩,⟨35333, by decide⟩,⟨35334, by decide⟩,⟨35335, by decide⟩,⟨35336, by decide⟩,⟨35337, by decide⟩,⟨35338, by decide⟩,⟨35339, by decide⟩,⟨35340, by decide⟩,⟨35341, by decide⟩,⟨35342, by decide⟩,⟨35343, by decide⟩,⟨35344, by decide⟩]
def part3 : List (Fin 77381) := [⟨35345, by decide⟩,⟨35346, by decide⟩,⟨35347, by decide⟩,⟨35348, by decide⟩,⟨35349, by decide⟩,⟨35350, by decide⟩,⟨35351, by decide⟩,⟨35352, by decide⟩,⟨35353, by decide⟩,⟨35354, by decide⟩,⟨35355, by decide⟩,⟨35356, by decide⟩,⟨35357, by decide⟩,⟨35358, by decide⟩,⟨35359, by decide⟩,⟨35360, by decide⟩]
def part4 : List (Fin 77381) := [⟨35361, by decide⟩,⟨35362, by decide⟩,⟨35363, by decide⟩,⟨35364, by decide⟩,⟨35365, by decide⟩,⟨35366, by decide⟩,⟨35367, by decide⟩,⟨35368, by decide⟩,⟨35369, by decide⟩,⟨35370, by decide⟩,⟨35371, by decide⟩,⟨35372, by decide⟩,⟨35373, by decide⟩,⟨35374, by decide⟩,⟨35375, by decide⟩,⟨35376, by decide⟩]
def part5 : List (Fin 77381) := [⟨35377, by decide⟩,⟨35378, by decide⟩,⟨35379, by decide⟩,⟨35380, by decide⟩,⟨35381, by decide⟩,⟨35382, by decide⟩,⟨35383, by decide⟩,⟨35384, by decide⟩,⟨35385, by decide⟩,⟨35386, by decide⟩,⟨35387, by decide⟩,⟨35388, by decide⟩,⟨35389, by decide⟩,⟨35390, by decide⟩,⟨35391, by decide⟩,⟨35392, by decide⟩]
def part6 : List (Fin 77381) := [⟨35393, by decide⟩,⟨35394, by decide⟩,⟨35395, by decide⟩,⟨35396, by decide⟩,⟨35397, by decide⟩,⟨35398, by decide⟩,⟨35399, by decide⟩,⟨35400, by decide⟩,⟨35401, by decide⟩,⟨35402, by decide⟩,⟨35403, by decide⟩,⟨35404, by decide⟩,⟨35405, by decide⟩,⟨35406, by decide⟩,⟨35407, by decide⟩,⟨35408, by decide⟩]
def part7 : List (Fin 77381) := [⟨35409, by decide⟩,⟨35410, by decide⟩,⟨35411, by decide⟩,⟨35412, by decide⟩,⟨35413, by decide⟩,⟨35414, by decide⟩,⟨35415, by decide⟩,⟨35416, by decide⟩,⟨35417, by decide⟩,⟨35418, by decide⟩,⟨35419, by decide⟩,⟨35420, by decide⟩,⟨35421, by decide⟩,⟨35422, by decide⟩,⟨35423, by decide⟩,⟨35424, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35297 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35297 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35297
