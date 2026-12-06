import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64451`: IDs 64451 … 64578

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64451 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64451
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64451, by decide⟩,⟨64452, by decide⟩,⟨64453, by decide⟩,⟨64454, by decide⟩,⟨64455, by decide⟩,⟨64456, by decide⟩,⟨64457, by decide⟩,⟨64458, by decide⟩,⟨64459, by decide⟩,⟨64460, by decide⟩,⟨64461, by decide⟩,⟨64462, by decide⟩,⟨64463, by decide⟩,⟨64464, by decide⟩,⟨64465, by decide⟩,⟨64466, by decide⟩]
def part1 : List (Fin 77381) := [⟨64467, by decide⟩,⟨64468, by decide⟩,⟨64469, by decide⟩,⟨64470, by decide⟩,⟨64471, by decide⟩,⟨64472, by decide⟩,⟨64473, by decide⟩,⟨64474, by decide⟩,⟨64475, by decide⟩,⟨64476, by decide⟩,⟨64477, by decide⟩,⟨64478, by decide⟩,⟨64479, by decide⟩,⟨64480, by decide⟩,⟨64481, by decide⟩,⟨64482, by decide⟩]
def part2 : List (Fin 77381) := [⟨64483, by decide⟩,⟨64484, by decide⟩,⟨64485, by decide⟩,⟨64486, by decide⟩,⟨64487, by decide⟩,⟨64488, by decide⟩,⟨64489, by decide⟩,⟨64490, by decide⟩,⟨64491, by decide⟩,⟨64492, by decide⟩,⟨64493, by decide⟩,⟨64494, by decide⟩,⟨64495, by decide⟩,⟨64496, by decide⟩,⟨64497, by decide⟩,⟨64498, by decide⟩]
def part3 : List (Fin 77381) := [⟨64499, by decide⟩,⟨64500, by decide⟩,⟨64501, by decide⟩,⟨64502, by decide⟩,⟨64503, by decide⟩,⟨64504, by decide⟩,⟨64505, by decide⟩,⟨64506, by decide⟩,⟨64507, by decide⟩,⟨64508, by decide⟩,⟨64509, by decide⟩,⟨64510, by decide⟩,⟨64511, by decide⟩,⟨64512, by decide⟩,⟨64513, by decide⟩,⟨64514, by decide⟩]
def part4 : List (Fin 77381) := [⟨64515, by decide⟩,⟨64516, by decide⟩,⟨64517, by decide⟩,⟨64518, by decide⟩,⟨64519, by decide⟩,⟨64520, by decide⟩,⟨64521, by decide⟩,⟨64522, by decide⟩,⟨64523, by decide⟩,⟨64524, by decide⟩,⟨64525, by decide⟩,⟨64526, by decide⟩,⟨64527, by decide⟩,⟨64528, by decide⟩,⟨64529, by decide⟩,⟨64530, by decide⟩]
def part5 : List (Fin 77381) := [⟨64531, by decide⟩,⟨64532, by decide⟩,⟨64533, by decide⟩,⟨64534, by decide⟩,⟨64535, by decide⟩,⟨64536, by decide⟩,⟨64537, by decide⟩,⟨64538, by decide⟩,⟨64539, by decide⟩,⟨64540, by decide⟩,⟨64541, by decide⟩,⟨64542, by decide⟩,⟨64543, by decide⟩,⟨64544, by decide⟩,⟨64545, by decide⟩,⟨64546, by decide⟩]
def part6 : List (Fin 77381) := [⟨64547, by decide⟩,⟨64548, by decide⟩,⟨64549, by decide⟩,⟨64550, by decide⟩,⟨64551, by decide⟩,⟨64552, by decide⟩,⟨64553, by decide⟩,⟨64554, by decide⟩,⟨64555, by decide⟩,⟨64556, by decide⟩,⟨64557, by decide⟩,⟨64558, by decide⟩,⟨64559, by decide⟩,⟨64560, by decide⟩,⟨64561, by decide⟩,⟨64562, by decide⟩]
def part7 : List (Fin 77381) := [⟨64563, by decide⟩,⟨64564, by decide⟩,⟨64565, by decide⟩,⟨64566, by decide⟩,⟨64567, by decide⟩,⟨64568, by decide⟩,⟨64569, by decide⟩,⟨64570, by decide⟩,⟨64571, by decide⟩,⟨64572, by decide⟩,⟨64573, by decide⟩,⟨64574, by decide⟩,⟨64575, by decide⟩,⟨64576, by decide⟩,⟨64577, by decide⟩,⟨64578, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64451 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64451 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64451
