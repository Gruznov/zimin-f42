import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34529`: IDs 34529 … 34656

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34529 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34529
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34529, by decide⟩,⟨34530, by decide⟩,⟨34531, by decide⟩,⟨34532, by decide⟩,⟨34533, by decide⟩,⟨34534, by decide⟩,⟨34535, by decide⟩,⟨34536, by decide⟩,⟨34537, by decide⟩,⟨34538, by decide⟩,⟨34539, by decide⟩,⟨34540, by decide⟩,⟨34541, by decide⟩,⟨34542, by decide⟩,⟨34543, by decide⟩,⟨34544, by decide⟩]
def part1 : List (Fin 77381) := [⟨34545, by decide⟩,⟨34546, by decide⟩,⟨34547, by decide⟩,⟨34548, by decide⟩,⟨34549, by decide⟩,⟨34550, by decide⟩,⟨34551, by decide⟩,⟨34552, by decide⟩,⟨34553, by decide⟩,⟨34554, by decide⟩,⟨34555, by decide⟩,⟨34556, by decide⟩,⟨34557, by decide⟩,⟨34558, by decide⟩,⟨34559, by decide⟩,⟨34560, by decide⟩]
def part2 : List (Fin 77381) := [⟨34561, by decide⟩,⟨34562, by decide⟩,⟨34563, by decide⟩,⟨34564, by decide⟩,⟨34565, by decide⟩,⟨34566, by decide⟩,⟨34567, by decide⟩,⟨34568, by decide⟩,⟨34569, by decide⟩,⟨34570, by decide⟩,⟨34571, by decide⟩,⟨34572, by decide⟩,⟨34573, by decide⟩,⟨34574, by decide⟩,⟨34575, by decide⟩,⟨34576, by decide⟩]
def part3 : List (Fin 77381) := [⟨34577, by decide⟩,⟨34578, by decide⟩,⟨34579, by decide⟩,⟨34580, by decide⟩,⟨34581, by decide⟩,⟨34582, by decide⟩,⟨34583, by decide⟩,⟨34584, by decide⟩,⟨34585, by decide⟩,⟨34586, by decide⟩,⟨34587, by decide⟩,⟨34588, by decide⟩,⟨34589, by decide⟩,⟨34590, by decide⟩,⟨34591, by decide⟩,⟨34592, by decide⟩]
def part4 : List (Fin 77381) := [⟨34593, by decide⟩,⟨34594, by decide⟩,⟨34595, by decide⟩,⟨34596, by decide⟩,⟨34597, by decide⟩,⟨34598, by decide⟩,⟨34599, by decide⟩,⟨34600, by decide⟩,⟨34601, by decide⟩,⟨34602, by decide⟩,⟨34603, by decide⟩,⟨34604, by decide⟩,⟨34605, by decide⟩,⟨34606, by decide⟩,⟨34607, by decide⟩,⟨34608, by decide⟩]
def part5 : List (Fin 77381) := [⟨34609, by decide⟩,⟨34610, by decide⟩,⟨34611, by decide⟩,⟨34612, by decide⟩,⟨34613, by decide⟩,⟨34614, by decide⟩,⟨34615, by decide⟩,⟨34616, by decide⟩,⟨34617, by decide⟩,⟨34618, by decide⟩,⟨34619, by decide⟩,⟨34620, by decide⟩,⟨34621, by decide⟩,⟨34622, by decide⟩,⟨34623, by decide⟩,⟨34624, by decide⟩]
def part6 : List (Fin 77381) := [⟨34625, by decide⟩,⟨34626, by decide⟩,⟨34627, by decide⟩,⟨34628, by decide⟩,⟨34629, by decide⟩,⟨34630, by decide⟩,⟨34631, by decide⟩,⟨34632, by decide⟩,⟨34633, by decide⟩,⟨34634, by decide⟩,⟨34635, by decide⟩,⟨34636, by decide⟩,⟨34637, by decide⟩,⟨34638, by decide⟩,⟨34639, by decide⟩,⟨34640, by decide⟩]
def part7 : List (Fin 77381) := [⟨34641, by decide⟩,⟨34642, by decide⟩,⟨34643, by decide⟩,⟨34644, by decide⟩,⟨34645, by decide⟩,⟨34646, by decide⟩,⟨34647, by decide⟩,⟨34648, by decide⟩,⟨34649, by decide⟩,⟨34650, by decide⟩,⟨34651, by decide⟩,⟨34652, by decide⟩,⟨34653, by decide⟩,⟨34654, by decide⟩,⟨34655, by decide⟩,⟨34656, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34529 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34529 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34529
