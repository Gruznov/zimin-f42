import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75421`: IDs 75421 … 75548

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75421 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75421
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75421, by decide⟩,⟨75422, by decide⟩,⟨75423, by decide⟩,⟨75424, by decide⟩,⟨75425, by decide⟩,⟨75426, by decide⟩,⟨75427, by decide⟩,⟨75428, by decide⟩,⟨75429, by decide⟩,⟨75430, by decide⟩,⟨75431, by decide⟩,⟨75432, by decide⟩,⟨75433, by decide⟩,⟨75434, by decide⟩,⟨75435, by decide⟩,⟨75436, by decide⟩]
def part1 : List (Fin 77381) := [⟨75437, by decide⟩,⟨75438, by decide⟩,⟨75439, by decide⟩,⟨75440, by decide⟩,⟨75441, by decide⟩,⟨75442, by decide⟩,⟨75443, by decide⟩,⟨75444, by decide⟩,⟨75445, by decide⟩,⟨75446, by decide⟩,⟨75447, by decide⟩,⟨75448, by decide⟩,⟨75449, by decide⟩,⟨75450, by decide⟩,⟨75451, by decide⟩,⟨75452, by decide⟩]
def part2 : List (Fin 77381) := [⟨75453, by decide⟩,⟨75454, by decide⟩,⟨75455, by decide⟩,⟨75456, by decide⟩,⟨75457, by decide⟩,⟨75458, by decide⟩,⟨75459, by decide⟩,⟨75460, by decide⟩,⟨75461, by decide⟩,⟨75462, by decide⟩,⟨75463, by decide⟩,⟨75464, by decide⟩,⟨75465, by decide⟩,⟨75466, by decide⟩,⟨75467, by decide⟩,⟨75468, by decide⟩]
def part3 : List (Fin 77381) := [⟨75469, by decide⟩,⟨75470, by decide⟩,⟨75471, by decide⟩,⟨75472, by decide⟩,⟨75473, by decide⟩,⟨75474, by decide⟩,⟨75475, by decide⟩,⟨75476, by decide⟩,⟨75477, by decide⟩,⟨75478, by decide⟩,⟨75479, by decide⟩,⟨75480, by decide⟩,⟨75481, by decide⟩,⟨75482, by decide⟩,⟨75483, by decide⟩,⟨75484, by decide⟩]
def part4 : List (Fin 77381) := [⟨75485, by decide⟩,⟨75486, by decide⟩,⟨75487, by decide⟩,⟨75488, by decide⟩,⟨75489, by decide⟩,⟨75490, by decide⟩,⟨75491, by decide⟩,⟨75492, by decide⟩,⟨75493, by decide⟩,⟨75494, by decide⟩,⟨75495, by decide⟩,⟨75496, by decide⟩,⟨75497, by decide⟩,⟨75498, by decide⟩,⟨75499, by decide⟩,⟨75500, by decide⟩]
def part5 : List (Fin 77381) := [⟨75501, by decide⟩,⟨75502, by decide⟩,⟨75503, by decide⟩,⟨75504, by decide⟩,⟨75505, by decide⟩,⟨75506, by decide⟩,⟨75507, by decide⟩,⟨75508, by decide⟩,⟨75509, by decide⟩,⟨75510, by decide⟩,⟨75511, by decide⟩,⟨75512, by decide⟩,⟨75513, by decide⟩,⟨75514, by decide⟩,⟨75515, by decide⟩,⟨75516, by decide⟩]
def part6 : List (Fin 77381) := [⟨75517, by decide⟩,⟨75518, by decide⟩,⟨75519, by decide⟩,⟨75520, by decide⟩,⟨75521, by decide⟩,⟨75522, by decide⟩,⟨75523, by decide⟩,⟨75524, by decide⟩,⟨75525, by decide⟩,⟨75526, by decide⟩,⟨75527, by decide⟩,⟨75528, by decide⟩,⟨75529, by decide⟩,⟨75530, by decide⟩,⟨75531, by decide⟩,⟨75532, by decide⟩]
def part7 : List (Fin 77381) := [⟨75533, by decide⟩,⟨75534, by decide⟩,⟨75535, by decide⟩,⟨75536, by decide⟩,⟨75537, by decide⟩,⟨75538, by decide⟩,⟨75539, by decide⟩,⟨75540, by decide⟩,⟨75541, by decide⟩,⟨75542, by decide⟩,⟨75543, by decide⟩,⟨75544, by decide⟩,⟨75545, by decide⟩,⟨75546, by decide⟩,⟨75547, by decide⟩,⟨75548, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75421 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75421 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75421
