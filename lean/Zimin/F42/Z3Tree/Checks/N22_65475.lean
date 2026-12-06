import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65475`: IDs 65475 … 65602

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65475 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65475
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65475, by decide⟩,⟨65476, by decide⟩,⟨65477, by decide⟩,⟨65478, by decide⟩,⟨65479, by decide⟩,⟨65480, by decide⟩,⟨65481, by decide⟩,⟨65482, by decide⟩,⟨65483, by decide⟩,⟨65484, by decide⟩,⟨65485, by decide⟩,⟨65486, by decide⟩,⟨65487, by decide⟩,⟨65488, by decide⟩,⟨65489, by decide⟩,⟨65490, by decide⟩]
def part1 : List (Fin 77381) := [⟨65491, by decide⟩,⟨65492, by decide⟩,⟨65493, by decide⟩,⟨65494, by decide⟩,⟨65495, by decide⟩,⟨65496, by decide⟩,⟨65497, by decide⟩,⟨65498, by decide⟩,⟨65499, by decide⟩,⟨65500, by decide⟩,⟨65501, by decide⟩,⟨65502, by decide⟩,⟨65503, by decide⟩,⟨65504, by decide⟩,⟨65505, by decide⟩,⟨65506, by decide⟩]
def part2 : List (Fin 77381) := [⟨65507, by decide⟩,⟨65508, by decide⟩,⟨65509, by decide⟩,⟨65510, by decide⟩,⟨65511, by decide⟩,⟨65512, by decide⟩,⟨65513, by decide⟩,⟨65514, by decide⟩,⟨65515, by decide⟩,⟨65516, by decide⟩,⟨65517, by decide⟩,⟨65518, by decide⟩,⟨65519, by decide⟩,⟨65520, by decide⟩,⟨65521, by decide⟩,⟨65522, by decide⟩]
def part3 : List (Fin 77381) := [⟨65523, by decide⟩,⟨65524, by decide⟩,⟨65525, by decide⟩,⟨65526, by decide⟩,⟨65527, by decide⟩,⟨65528, by decide⟩,⟨65529, by decide⟩,⟨65530, by decide⟩,⟨65531, by decide⟩,⟨65532, by decide⟩,⟨65533, by decide⟩,⟨65534, by decide⟩,⟨65535, by decide⟩,⟨65536, by decide⟩,⟨65537, by decide⟩,⟨65538, by decide⟩]
def part4 : List (Fin 77381) := [⟨65539, by decide⟩,⟨65540, by decide⟩,⟨65541, by decide⟩,⟨65542, by decide⟩,⟨65543, by decide⟩,⟨65544, by decide⟩,⟨65545, by decide⟩,⟨65546, by decide⟩,⟨65547, by decide⟩,⟨65548, by decide⟩,⟨65549, by decide⟩,⟨65550, by decide⟩,⟨65551, by decide⟩,⟨65552, by decide⟩,⟨65553, by decide⟩,⟨65554, by decide⟩]
def part5 : List (Fin 77381) := [⟨65555, by decide⟩,⟨65556, by decide⟩,⟨65557, by decide⟩,⟨65558, by decide⟩,⟨65559, by decide⟩,⟨65560, by decide⟩,⟨65561, by decide⟩,⟨65562, by decide⟩,⟨65563, by decide⟩,⟨65564, by decide⟩,⟨65565, by decide⟩,⟨65566, by decide⟩,⟨65567, by decide⟩,⟨65568, by decide⟩,⟨65569, by decide⟩,⟨65570, by decide⟩]
def part6 : List (Fin 77381) := [⟨65571, by decide⟩,⟨65572, by decide⟩,⟨65573, by decide⟩,⟨65574, by decide⟩,⟨65575, by decide⟩,⟨65576, by decide⟩,⟨65577, by decide⟩,⟨65578, by decide⟩,⟨65579, by decide⟩,⟨65580, by decide⟩,⟨65581, by decide⟩,⟨65582, by decide⟩,⟨65583, by decide⟩,⟨65584, by decide⟩,⟨65585, by decide⟩,⟨65586, by decide⟩]
def part7 : List (Fin 77381) := [⟨65587, by decide⟩,⟨65588, by decide⟩,⟨65589, by decide⟩,⟨65590, by decide⟩,⟨65591, by decide⟩,⟨65592, by decide⟩,⟨65593, by decide⟩,⟨65594, by decide⟩,⟨65595, by decide⟩,⟨65596, by decide⟩,⟨65597, by decide⟩,⟨65598, by decide⟩,⟨65599, by decide⟩,⟨65600, by decide⟩,⟨65601, by decide⟩,⟨65602, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65475 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65475 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65475
