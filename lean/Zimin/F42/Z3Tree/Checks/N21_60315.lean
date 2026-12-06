import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60315`: IDs 60315 … 60442

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60315 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60315
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60315, by decide⟩,⟨60316, by decide⟩,⟨60317, by decide⟩,⟨60318, by decide⟩,⟨60319, by decide⟩,⟨60320, by decide⟩,⟨60321, by decide⟩,⟨60322, by decide⟩,⟨60323, by decide⟩,⟨60324, by decide⟩,⟨60325, by decide⟩,⟨60326, by decide⟩,⟨60327, by decide⟩,⟨60328, by decide⟩,⟨60329, by decide⟩,⟨60330, by decide⟩]
def part1 : List (Fin 77381) := [⟨60331, by decide⟩,⟨60332, by decide⟩,⟨60333, by decide⟩,⟨60334, by decide⟩,⟨60335, by decide⟩,⟨60336, by decide⟩,⟨60337, by decide⟩,⟨60338, by decide⟩,⟨60339, by decide⟩,⟨60340, by decide⟩,⟨60341, by decide⟩,⟨60342, by decide⟩,⟨60343, by decide⟩,⟨60344, by decide⟩,⟨60345, by decide⟩,⟨60346, by decide⟩]
def part2 : List (Fin 77381) := [⟨60347, by decide⟩,⟨60348, by decide⟩,⟨60349, by decide⟩,⟨60350, by decide⟩,⟨60351, by decide⟩,⟨60352, by decide⟩,⟨60353, by decide⟩,⟨60354, by decide⟩,⟨60355, by decide⟩,⟨60356, by decide⟩,⟨60357, by decide⟩,⟨60358, by decide⟩,⟨60359, by decide⟩,⟨60360, by decide⟩,⟨60361, by decide⟩,⟨60362, by decide⟩]
def part3 : List (Fin 77381) := [⟨60363, by decide⟩,⟨60364, by decide⟩,⟨60365, by decide⟩,⟨60366, by decide⟩,⟨60367, by decide⟩,⟨60368, by decide⟩,⟨60369, by decide⟩,⟨60370, by decide⟩,⟨60371, by decide⟩,⟨60372, by decide⟩,⟨60373, by decide⟩,⟨60374, by decide⟩,⟨60375, by decide⟩,⟨60376, by decide⟩,⟨60377, by decide⟩,⟨60378, by decide⟩]
def part4 : List (Fin 77381) := [⟨60379, by decide⟩,⟨60380, by decide⟩,⟨60381, by decide⟩,⟨60382, by decide⟩,⟨60383, by decide⟩,⟨60384, by decide⟩,⟨60385, by decide⟩,⟨60386, by decide⟩,⟨60387, by decide⟩,⟨60388, by decide⟩,⟨60389, by decide⟩,⟨60390, by decide⟩,⟨60391, by decide⟩,⟨60392, by decide⟩,⟨60393, by decide⟩,⟨60394, by decide⟩]
def part5 : List (Fin 77381) := [⟨60395, by decide⟩,⟨60396, by decide⟩,⟨60397, by decide⟩,⟨60398, by decide⟩,⟨60399, by decide⟩,⟨60400, by decide⟩,⟨60401, by decide⟩,⟨60402, by decide⟩,⟨60403, by decide⟩,⟨60404, by decide⟩,⟨60405, by decide⟩,⟨60406, by decide⟩,⟨60407, by decide⟩,⟨60408, by decide⟩,⟨60409, by decide⟩,⟨60410, by decide⟩]
def part6 : List (Fin 77381) := [⟨60411, by decide⟩,⟨60412, by decide⟩,⟨60413, by decide⟩,⟨60414, by decide⟩,⟨60415, by decide⟩,⟨60416, by decide⟩,⟨60417, by decide⟩,⟨60418, by decide⟩,⟨60419, by decide⟩,⟨60420, by decide⟩,⟨60421, by decide⟩,⟨60422, by decide⟩,⟨60423, by decide⟩,⟨60424, by decide⟩,⟨60425, by decide⟩,⟨60426, by decide⟩]
def part7 : List (Fin 77381) := [⟨60427, by decide⟩,⟨60428, by decide⟩,⟨60429, by decide⟩,⟨60430, by decide⟩,⟨60431, by decide⟩,⟨60432, by decide⟩,⟨60433, by decide⟩,⟨60434, by decide⟩,⟨60435, by decide⟩,⟨60436, by decide⟩,⟨60437, by decide⟩,⟨60438, by decide⟩,⟨60439, by decide⟩,⟨60440, by decide⟩,⟨60441, by decide⟩,⟨60442, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60315 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60315 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60315
