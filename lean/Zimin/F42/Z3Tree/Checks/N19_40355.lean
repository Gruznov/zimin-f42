import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40355`: IDs 40355 … 40482

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40355 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40355
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40355, by decide⟩,⟨40356, by decide⟩,⟨40357, by decide⟩,⟨40358, by decide⟩,⟨40359, by decide⟩,⟨40360, by decide⟩,⟨40361, by decide⟩,⟨40362, by decide⟩,⟨40363, by decide⟩,⟨40364, by decide⟩,⟨40365, by decide⟩,⟨40366, by decide⟩,⟨40367, by decide⟩,⟨40368, by decide⟩,⟨40369, by decide⟩,⟨40370, by decide⟩]
def part1 : List (Fin 77381) := [⟨40371, by decide⟩,⟨40372, by decide⟩,⟨40373, by decide⟩,⟨40374, by decide⟩,⟨40375, by decide⟩,⟨40376, by decide⟩,⟨40377, by decide⟩,⟨40378, by decide⟩,⟨40379, by decide⟩,⟨40380, by decide⟩,⟨40381, by decide⟩,⟨40382, by decide⟩,⟨40383, by decide⟩,⟨40384, by decide⟩,⟨40385, by decide⟩,⟨40386, by decide⟩]
def part2 : List (Fin 77381) := [⟨40387, by decide⟩,⟨40388, by decide⟩,⟨40389, by decide⟩,⟨40390, by decide⟩,⟨40391, by decide⟩,⟨40392, by decide⟩,⟨40393, by decide⟩,⟨40394, by decide⟩,⟨40395, by decide⟩,⟨40396, by decide⟩,⟨40397, by decide⟩,⟨40398, by decide⟩,⟨40399, by decide⟩,⟨40400, by decide⟩,⟨40401, by decide⟩,⟨40402, by decide⟩]
def part3 : List (Fin 77381) := [⟨40403, by decide⟩,⟨40404, by decide⟩,⟨40405, by decide⟩,⟨40406, by decide⟩,⟨40407, by decide⟩,⟨40408, by decide⟩,⟨40409, by decide⟩,⟨40410, by decide⟩,⟨40411, by decide⟩,⟨40412, by decide⟩,⟨40413, by decide⟩,⟨40414, by decide⟩,⟨40415, by decide⟩,⟨40416, by decide⟩,⟨40417, by decide⟩,⟨40418, by decide⟩]
def part4 : List (Fin 77381) := [⟨40419, by decide⟩,⟨40420, by decide⟩,⟨40421, by decide⟩,⟨40422, by decide⟩,⟨40423, by decide⟩,⟨40424, by decide⟩,⟨40425, by decide⟩,⟨40426, by decide⟩,⟨40427, by decide⟩,⟨40428, by decide⟩,⟨40429, by decide⟩,⟨40430, by decide⟩,⟨40431, by decide⟩,⟨40432, by decide⟩,⟨40433, by decide⟩,⟨40434, by decide⟩]
def part5 : List (Fin 77381) := [⟨40435, by decide⟩,⟨40436, by decide⟩,⟨40437, by decide⟩,⟨40438, by decide⟩,⟨40439, by decide⟩,⟨40440, by decide⟩,⟨40441, by decide⟩,⟨40442, by decide⟩,⟨40443, by decide⟩,⟨40444, by decide⟩,⟨40445, by decide⟩,⟨40446, by decide⟩,⟨40447, by decide⟩,⟨40448, by decide⟩,⟨40449, by decide⟩,⟨40450, by decide⟩]
def part6 : List (Fin 77381) := [⟨40451, by decide⟩,⟨40452, by decide⟩,⟨40453, by decide⟩,⟨40454, by decide⟩,⟨40455, by decide⟩,⟨40456, by decide⟩,⟨40457, by decide⟩,⟨40458, by decide⟩,⟨40459, by decide⟩,⟨40460, by decide⟩,⟨40461, by decide⟩,⟨40462, by decide⟩,⟨40463, by decide⟩,⟨40464, by decide⟩,⟨40465, by decide⟩,⟨40466, by decide⟩]
def part7 : List (Fin 77381) := [⟨40467, by decide⟩,⟨40468, by decide⟩,⟨40469, by decide⟩,⟨40470, by decide⟩,⟨40471, by decide⟩,⟨40472, by decide⟩,⟨40473, by decide⟩,⟨40474, by decide⟩,⟨40475, by decide⟩,⟨40476, by decide⟩,⟨40477, by decide⟩,⟨40478, by decide⟩,⟨40479, by decide⟩,⟨40480, by decide⟩,⟨40481, by decide⟩,⟨40482, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40355 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40355 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40355
