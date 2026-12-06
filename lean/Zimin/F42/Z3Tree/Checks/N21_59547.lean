import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59547`: IDs 59547 … 59674

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59547 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59547
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59547, by decide⟩,⟨59548, by decide⟩,⟨59549, by decide⟩,⟨59550, by decide⟩,⟨59551, by decide⟩,⟨59552, by decide⟩,⟨59553, by decide⟩,⟨59554, by decide⟩,⟨59555, by decide⟩,⟨59556, by decide⟩,⟨59557, by decide⟩,⟨59558, by decide⟩,⟨59559, by decide⟩,⟨59560, by decide⟩,⟨59561, by decide⟩,⟨59562, by decide⟩]
def part1 : List (Fin 77381) := [⟨59563, by decide⟩,⟨59564, by decide⟩,⟨59565, by decide⟩,⟨59566, by decide⟩,⟨59567, by decide⟩,⟨59568, by decide⟩,⟨59569, by decide⟩,⟨59570, by decide⟩,⟨59571, by decide⟩,⟨59572, by decide⟩,⟨59573, by decide⟩,⟨59574, by decide⟩,⟨59575, by decide⟩,⟨59576, by decide⟩,⟨59577, by decide⟩,⟨59578, by decide⟩]
def part2 : List (Fin 77381) := [⟨59579, by decide⟩,⟨59580, by decide⟩,⟨59581, by decide⟩,⟨59582, by decide⟩,⟨59583, by decide⟩,⟨59584, by decide⟩,⟨59585, by decide⟩,⟨59586, by decide⟩,⟨59587, by decide⟩,⟨59588, by decide⟩,⟨59589, by decide⟩,⟨59590, by decide⟩,⟨59591, by decide⟩,⟨59592, by decide⟩,⟨59593, by decide⟩,⟨59594, by decide⟩]
def part3 : List (Fin 77381) := [⟨59595, by decide⟩,⟨59596, by decide⟩,⟨59597, by decide⟩,⟨59598, by decide⟩,⟨59599, by decide⟩,⟨59600, by decide⟩,⟨59601, by decide⟩,⟨59602, by decide⟩,⟨59603, by decide⟩,⟨59604, by decide⟩,⟨59605, by decide⟩,⟨59606, by decide⟩,⟨59607, by decide⟩,⟨59608, by decide⟩,⟨59609, by decide⟩,⟨59610, by decide⟩]
def part4 : List (Fin 77381) := [⟨59611, by decide⟩,⟨59612, by decide⟩,⟨59613, by decide⟩,⟨59614, by decide⟩,⟨59615, by decide⟩,⟨59616, by decide⟩,⟨59617, by decide⟩,⟨59618, by decide⟩,⟨59619, by decide⟩,⟨59620, by decide⟩,⟨59621, by decide⟩,⟨59622, by decide⟩,⟨59623, by decide⟩,⟨59624, by decide⟩,⟨59625, by decide⟩,⟨59626, by decide⟩]
def part5 : List (Fin 77381) := [⟨59627, by decide⟩,⟨59628, by decide⟩,⟨59629, by decide⟩,⟨59630, by decide⟩,⟨59631, by decide⟩,⟨59632, by decide⟩,⟨59633, by decide⟩,⟨59634, by decide⟩,⟨59635, by decide⟩,⟨59636, by decide⟩,⟨59637, by decide⟩,⟨59638, by decide⟩,⟨59639, by decide⟩,⟨59640, by decide⟩,⟨59641, by decide⟩,⟨59642, by decide⟩]
def part6 : List (Fin 77381) := [⟨59643, by decide⟩,⟨59644, by decide⟩,⟨59645, by decide⟩,⟨59646, by decide⟩,⟨59647, by decide⟩,⟨59648, by decide⟩,⟨59649, by decide⟩,⟨59650, by decide⟩,⟨59651, by decide⟩,⟨59652, by decide⟩,⟨59653, by decide⟩,⟨59654, by decide⟩,⟨59655, by decide⟩,⟨59656, by decide⟩,⟨59657, by decide⟩,⟨59658, by decide⟩]
def part7 : List (Fin 77381) := [⟨59659, by decide⟩,⟨59660, by decide⟩,⟨59661, by decide⟩,⟨59662, by decide⟩,⟨59663, by decide⟩,⟨59664, by decide⟩,⟨59665, by decide⟩,⟨59666, by decide⟩,⟨59667, by decide⟩,⟨59668, by decide⟩,⟨59669, by decide⟩,⟨59670, by decide⟩,⟨59671, by decide⟩,⟨59672, by decide⟩,⟨59673, by decide⟩,⟨59674, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59547 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59547 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59547
