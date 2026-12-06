import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45475`: IDs 45475 … 45602

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45475 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45475
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45475, by decide⟩,⟨45476, by decide⟩,⟨45477, by decide⟩,⟨45478, by decide⟩,⟨45479, by decide⟩,⟨45480, by decide⟩,⟨45481, by decide⟩,⟨45482, by decide⟩,⟨45483, by decide⟩,⟨45484, by decide⟩,⟨45485, by decide⟩,⟨45486, by decide⟩,⟨45487, by decide⟩,⟨45488, by decide⟩,⟨45489, by decide⟩,⟨45490, by decide⟩]
def part1 : List (Fin 77381) := [⟨45491, by decide⟩,⟨45492, by decide⟩,⟨45493, by decide⟩,⟨45494, by decide⟩,⟨45495, by decide⟩,⟨45496, by decide⟩,⟨45497, by decide⟩,⟨45498, by decide⟩,⟨45499, by decide⟩,⟨45500, by decide⟩,⟨45501, by decide⟩,⟨45502, by decide⟩,⟨45503, by decide⟩,⟨45504, by decide⟩,⟨45505, by decide⟩,⟨45506, by decide⟩]
def part2 : List (Fin 77381) := [⟨45507, by decide⟩,⟨45508, by decide⟩,⟨45509, by decide⟩,⟨45510, by decide⟩,⟨45511, by decide⟩,⟨45512, by decide⟩,⟨45513, by decide⟩,⟨45514, by decide⟩,⟨45515, by decide⟩,⟨45516, by decide⟩,⟨45517, by decide⟩,⟨45518, by decide⟩,⟨45519, by decide⟩,⟨45520, by decide⟩,⟨45521, by decide⟩,⟨45522, by decide⟩]
def part3 : List (Fin 77381) := [⟨45523, by decide⟩,⟨45524, by decide⟩,⟨45525, by decide⟩,⟨45526, by decide⟩,⟨45527, by decide⟩,⟨45528, by decide⟩,⟨45529, by decide⟩,⟨45530, by decide⟩,⟨45531, by decide⟩,⟨45532, by decide⟩,⟨45533, by decide⟩,⟨45534, by decide⟩,⟨45535, by decide⟩,⟨45536, by decide⟩,⟨45537, by decide⟩,⟨45538, by decide⟩]
def part4 : List (Fin 77381) := [⟨45539, by decide⟩,⟨45540, by decide⟩,⟨45541, by decide⟩,⟨45542, by decide⟩,⟨45543, by decide⟩,⟨45544, by decide⟩,⟨45545, by decide⟩,⟨45546, by decide⟩,⟨45547, by decide⟩,⟨45548, by decide⟩,⟨45549, by decide⟩,⟨45550, by decide⟩,⟨45551, by decide⟩,⟨45552, by decide⟩,⟨45553, by decide⟩,⟨45554, by decide⟩]
def part5 : List (Fin 77381) := [⟨45555, by decide⟩,⟨45556, by decide⟩,⟨45557, by decide⟩,⟨45558, by decide⟩,⟨45559, by decide⟩,⟨45560, by decide⟩,⟨45561, by decide⟩,⟨45562, by decide⟩,⟨45563, by decide⟩,⟨45564, by decide⟩,⟨45565, by decide⟩,⟨45566, by decide⟩,⟨45567, by decide⟩,⟨45568, by decide⟩,⟨45569, by decide⟩,⟨45570, by decide⟩]
def part6 : List (Fin 77381) := [⟨45571, by decide⟩,⟨45572, by decide⟩,⟨45573, by decide⟩,⟨45574, by decide⟩,⟨45575, by decide⟩,⟨45576, by decide⟩,⟨45577, by decide⟩,⟨45578, by decide⟩,⟨45579, by decide⟩,⟨45580, by decide⟩,⟨45581, by decide⟩,⟨45582, by decide⟩,⟨45583, by decide⟩,⟨45584, by decide⟩,⟨45585, by decide⟩,⟨45586, by decide⟩]
def part7 : List (Fin 77381) := [⟨45587, by decide⟩,⟨45588, by decide⟩,⟨45589, by decide⟩,⟨45590, by decide⟩,⟨45591, by decide⟩,⟨45592, by decide⟩,⟨45593, by decide⟩,⟨45594, by decide⟩,⟨45595, by decide⟩,⟨45596, by decide⟩,⟨45597, by decide⟩,⟨45598, by decide⟩,⟨45599, by decide⟩,⟨45600, by decide⟩,⟨45601, by decide⟩,⟨45602, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45475 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45475 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45475
