import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52307`: IDs 52307 … 52434

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52307 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52307
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52307, by decide⟩,⟨52308, by decide⟩,⟨52309, by decide⟩,⟨52310, by decide⟩,⟨52311, by decide⟩,⟨52312, by decide⟩,⟨52313, by decide⟩,⟨52314, by decide⟩,⟨52315, by decide⟩,⟨52316, by decide⟩,⟨52317, by decide⟩,⟨52318, by decide⟩,⟨52319, by decide⟩,⟨52320, by decide⟩,⟨52321, by decide⟩,⟨52322, by decide⟩]
def part1 : List (Fin 77381) := [⟨52323, by decide⟩,⟨52324, by decide⟩,⟨52325, by decide⟩,⟨52326, by decide⟩,⟨52327, by decide⟩,⟨52328, by decide⟩,⟨52329, by decide⟩,⟨52330, by decide⟩,⟨52331, by decide⟩,⟨52332, by decide⟩,⟨52333, by decide⟩,⟨52334, by decide⟩,⟨52335, by decide⟩,⟨52336, by decide⟩,⟨52337, by decide⟩,⟨52338, by decide⟩]
def part2 : List (Fin 77381) := [⟨52339, by decide⟩,⟨52340, by decide⟩,⟨52341, by decide⟩,⟨52342, by decide⟩,⟨52343, by decide⟩,⟨52344, by decide⟩,⟨52345, by decide⟩,⟨52346, by decide⟩,⟨52347, by decide⟩,⟨52348, by decide⟩,⟨52349, by decide⟩,⟨52350, by decide⟩,⟨52351, by decide⟩,⟨52352, by decide⟩,⟨52353, by decide⟩,⟨52354, by decide⟩]
def part3 : List (Fin 77381) := [⟨52355, by decide⟩,⟨52356, by decide⟩,⟨52357, by decide⟩,⟨52358, by decide⟩,⟨52359, by decide⟩,⟨52360, by decide⟩,⟨52361, by decide⟩,⟨52362, by decide⟩,⟨52363, by decide⟩,⟨52364, by decide⟩,⟨52365, by decide⟩,⟨52366, by decide⟩,⟨52367, by decide⟩,⟨52368, by decide⟩,⟨52369, by decide⟩,⟨52370, by decide⟩]
def part4 : List (Fin 77381) := [⟨52371, by decide⟩,⟨52372, by decide⟩,⟨52373, by decide⟩,⟨52374, by decide⟩,⟨52375, by decide⟩,⟨52376, by decide⟩,⟨52377, by decide⟩,⟨52378, by decide⟩,⟨52379, by decide⟩,⟨52380, by decide⟩,⟨52381, by decide⟩,⟨52382, by decide⟩,⟨52383, by decide⟩,⟨52384, by decide⟩,⟨52385, by decide⟩,⟨52386, by decide⟩]
def part5 : List (Fin 77381) := [⟨52387, by decide⟩,⟨52388, by decide⟩,⟨52389, by decide⟩,⟨52390, by decide⟩,⟨52391, by decide⟩,⟨52392, by decide⟩,⟨52393, by decide⟩,⟨52394, by decide⟩,⟨52395, by decide⟩,⟨52396, by decide⟩,⟨52397, by decide⟩,⟨52398, by decide⟩,⟨52399, by decide⟩,⟨52400, by decide⟩,⟨52401, by decide⟩,⟨52402, by decide⟩]
def part6 : List (Fin 77381) := [⟨52403, by decide⟩,⟨52404, by decide⟩,⟨52405, by decide⟩,⟨52406, by decide⟩,⟨52407, by decide⟩,⟨52408, by decide⟩,⟨52409, by decide⟩,⟨52410, by decide⟩,⟨52411, by decide⟩,⟨52412, by decide⟩,⟨52413, by decide⟩,⟨52414, by decide⟩,⟨52415, by decide⟩,⟨52416, by decide⟩,⟨52417, by decide⟩,⟨52418, by decide⟩]
def part7 : List (Fin 77381) := [⟨52419, by decide⟩,⟨52420, by decide⟩,⟨52421, by decide⟩,⟨52422, by decide⟩,⟨52423, by decide⟩,⟨52424, by decide⟩,⟨52425, by decide⟩,⟨52426, by decide⟩,⟨52427, by decide⟩,⟨52428, by decide⟩,⟨52429, by decide⟩,⟨52430, by decide⟩,⟨52431, by decide⟩,⟨52432, by decide⟩,⟨52433, by decide⟩,⟨52434, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52307 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52307 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52307
