import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44451`: IDs 44451 … 44578

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44451 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44451
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44451, by decide⟩,⟨44452, by decide⟩,⟨44453, by decide⟩,⟨44454, by decide⟩,⟨44455, by decide⟩,⟨44456, by decide⟩,⟨44457, by decide⟩,⟨44458, by decide⟩,⟨44459, by decide⟩,⟨44460, by decide⟩,⟨44461, by decide⟩,⟨44462, by decide⟩,⟨44463, by decide⟩,⟨44464, by decide⟩,⟨44465, by decide⟩,⟨44466, by decide⟩]
def part1 : List (Fin 77381) := [⟨44467, by decide⟩,⟨44468, by decide⟩,⟨44469, by decide⟩,⟨44470, by decide⟩,⟨44471, by decide⟩,⟨44472, by decide⟩,⟨44473, by decide⟩,⟨44474, by decide⟩,⟨44475, by decide⟩,⟨44476, by decide⟩,⟨44477, by decide⟩,⟨44478, by decide⟩,⟨44479, by decide⟩,⟨44480, by decide⟩,⟨44481, by decide⟩,⟨44482, by decide⟩]
def part2 : List (Fin 77381) := [⟨44483, by decide⟩,⟨44484, by decide⟩,⟨44485, by decide⟩,⟨44486, by decide⟩,⟨44487, by decide⟩,⟨44488, by decide⟩,⟨44489, by decide⟩,⟨44490, by decide⟩,⟨44491, by decide⟩,⟨44492, by decide⟩,⟨44493, by decide⟩,⟨44494, by decide⟩,⟨44495, by decide⟩,⟨44496, by decide⟩,⟨44497, by decide⟩,⟨44498, by decide⟩]
def part3 : List (Fin 77381) := [⟨44499, by decide⟩,⟨44500, by decide⟩,⟨44501, by decide⟩,⟨44502, by decide⟩,⟨44503, by decide⟩,⟨44504, by decide⟩,⟨44505, by decide⟩,⟨44506, by decide⟩,⟨44507, by decide⟩,⟨44508, by decide⟩,⟨44509, by decide⟩,⟨44510, by decide⟩,⟨44511, by decide⟩,⟨44512, by decide⟩,⟨44513, by decide⟩,⟨44514, by decide⟩]
def part4 : List (Fin 77381) := [⟨44515, by decide⟩,⟨44516, by decide⟩,⟨44517, by decide⟩,⟨44518, by decide⟩,⟨44519, by decide⟩,⟨44520, by decide⟩,⟨44521, by decide⟩,⟨44522, by decide⟩,⟨44523, by decide⟩,⟨44524, by decide⟩,⟨44525, by decide⟩,⟨44526, by decide⟩,⟨44527, by decide⟩,⟨44528, by decide⟩,⟨44529, by decide⟩,⟨44530, by decide⟩]
def part5 : List (Fin 77381) := [⟨44531, by decide⟩,⟨44532, by decide⟩,⟨44533, by decide⟩,⟨44534, by decide⟩,⟨44535, by decide⟩,⟨44536, by decide⟩,⟨44537, by decide⟩,⟨44538, by decide⟩,⟨44539, by decide⟩,⟨44540, by decide⟩,⟨44541, by decide⟩,⟨44542, by decide⟩,⟨44543, by decide⟩,⟨44544, by decide⟩,⟨44545, by decide⟩,⟨44546, by decide⟩]
def part6 : List (Fin 77381) := [⟨44547, by decide⟩,⟨44548, by decide⟩,⟨44549, by decide⟩,⟨44550, by decide⟩,⟨44551, by decide⟩,⟨44552, by decide⟩,⟨44553, by decide⟩,⟨44554, by decide⟩,⟨44555, by decide⟩,⟨44556, by decide⟩,⟨44557, by decide⟩,⟨44558, by decide⟩,⟨44559, by decide⟩,⟨44560, by decide⟩,⟨44561, by decide⟩,⟨44562, by decide⟩]
def part7 : List (Fin 77381) := [⟨44563, by decide⟩,⟨44564, by decide⟩,⟨44565, by decide⟩,⟨44566, by decide⟩,⟨44567, by decide⟩,⟨44568, by decide⟩,⟨44569, by decide⟩,⟨44570, by decide⟩,⟨44571, by decide⟩,⟨44572, by decide⟩,⟨44573, by decide⟩,⟨44574, by decide⟩,⟨44575, by decide⟩,⟨44576, by decide⟩,⟨44577, by decide⟩,⟨44578, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44451 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44451 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44451
