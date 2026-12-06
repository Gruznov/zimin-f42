import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13335`: IDs 13335 … 13462

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13335 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13335
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13335, by decide⟩,⟨13336, by decide⟩,⟨13337, by decide⟩,⟨13338, by decide⟩,⟨13339, by decide⟩,⟨13340, by decide⟩,⟨13341, by decide⟩,⟨13342, by decide⟩,⟨13343, by decide⟩,⟨13344, by decide⟩,⟨13345, by decide⟩,⟨13346, by decide⟩,⟨13347, by decide⟩,⟨13348, by decide⟩,⟨13349, by decide⟩,⟨13350, by decide⟩]
def part1 : List (Fin 77381) := [⟨13351, by decide⟩,⟨13352, by decide⟩,⟨13353, by decide⟩,⟨13354, by decide⟩,⟨13355, by decide⟩,⟨13356, by decide⟩,⟨13357, by decide⟩,⟨13358, by decide⟩,⟨13359, by decide⟩,⟨13360, by decide⟩,⟨13361, by decide⟩,⟨13362, by decide⟩,⟨13363, by decide⟩,⟨13364, by decide⟩,⟨13365, by decide⟩,⟨13366, by decide⟩]
def part2 : List (Fin 77381) := [⟨13367, by decide⟩,⟨13368, by decide⟩,⟨13369, by decide⟩,⟨13370, by decide⟩,⟨13371, by decide⟩,⟨13372, by decide⟩,⟨13373, by decide⟩,⟨13374, by decide⟩,⟨13375, by decide⟩,⟨13376, by decide⟩,⟨13377, by decide⟩,⟨13378, by decide⟩,⟨13379, by decide⟩,⟨13380, by decide⟩,⟨13381, by decide⟩,⟨13382, by decide⟩]
def part3 : List (Fin 77381) := [⟨13383, by decide⟩,⟨13384, by decide⟩,⟨13385, by decide⟩,⟨13386, by decide⟩,⟨13387, by decide⟩,⟨13388, by decide⟩,⟨13389, by decide⟩,⟨13390, by decide⟩,⟨13391, by decide⟩,⟨13392, by decide⟩,⟨13393, by decide⟩,⟨13394, by decide⟩,⟨13395, by decide⟩,⟨13396, by decide⟩,⟨13397, by decide⟩,⟨13398, by decide⟩]
def part4 : List (Fin 77381) := [⟨13399, by decide⟩,⟨13400, by decide⟩,⟨13401, by decide⟩,⟨13402, by decide⟩,⟨13403, by decide⟩,⟨13404, by decide⟩,⟨13405, by decide⟩,⟨13406, by decide⟩,⟨13407, by decide⟩,⟨13408, by decide⟩,⟨13409, by decide⟩,⟨13410, by decide⟩,⟨13411, by decide⟩,⟨13412, by decide⟩,⟨13413, by decide⟩,⟨13414, by decide⟩]
def part5 : List (Fin 77381) := [⟨13415, by decide⟩,⟨13416, by decide⟩,⟨13417, by decide⟩,⟨13418, by decide⟩,⟨13419, by decide⟩,⟨13420, by decide⟩,⟨13421, by decide⟩,⟨13422, by decide⟩,⟨13423, by decide⟩,⟨13424, by decide⟩,⟨13425, by decide⟩,⟨13426, by decide⟩,⟨13427, by decide⟩,⟨13428, by decide⟩,⟨13429, by decide⟩,⟨13430, by decide⟩]
def part6 : List (Fin 77381) := [⟨13431, by decide⟩,⟨13432, by decide⟩,⟨13433, by decide⟩,⟨13434, by decide⟩,⟨13435, by decide⟩,⟨13436, by decide⟩,⟨13437, by decide⟩,⟨13438, by decide⟩,⟨13439, by decide⟩,⟨13440, by decide⟩,⟨13441, by decide⟩,⟨13442, by decide⟩,⟨13443, by decide⟩,⟨13444, by decide⟩,⟨13445, by decide⟩,⟨13446, by decide⟩]
def part7 : List (Fin 77381) := [⟨13447, by decide⟩,⟨13448, by decide⟩,⟨13449, by decide⟩,⟨13450, by decide⟩,⟨13451, by decide⟩,⟨13452, by decide⟩,⟨13453, by decide⟩,⟨13454, by decide⟩,⟨13455, by decide⟩,⟨13456, by decide⟩,⟨13457, by decide⟩,⟨13458, by decide⟩,⟨13459, by decide⟩,⟨13460, by decide⟩,⟨13461, by decide⟩,⟨13462, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13335 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13335 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13335
