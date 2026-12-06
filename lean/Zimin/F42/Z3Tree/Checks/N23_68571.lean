import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68571`: IDs 68571 … 68698

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68571 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68571
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68571, by decide⟩,⟨68572, by decide⟩,⟨68573, by decide⟩,⟨68574, by decide⟩,⟨68575, by decide⟩,⟨68576, by decide⟩,⟨68577, by decide⟩,⟨68578, by decide⟩,⟨68579, by decide⟩,⟨68580, by decide⟩,⟨68581, by decide⟩,⟨68582, by decide⟩,⟨68583, by decide⟩,⟨68584, by decide⟩,⟨68585, by decide⟩,⟨68586, by decide⟩]
def part1 : List (Fin 77381) := [⟨68587, by decide⟩,⟨68588, by decide⟩,⟨68589, by decide⟩,⟨68590, by decide⟩,⟨68591, by decide⟩,⟨68592, by decide⟩,⟨68593, by decide⟩,⟨68594, by decide⟩,⟨68595, by decide⟩,⟨68596, by decide⟩,⟨68597, by decide⟩,⟨68598, by decide⟩,⟨68599, by decide⟩,⟨68600, by decide⟩,⟨68601, by decide⟩,⟨68602, by decide⟩]
def part2 : List (Fin 77381) := [⟨68603, by decide⟩,⟨68604, by decide⟩,⟨68605, by decide⟩,⟨68606, by decide⟩,⟨68607, by decide⟩,⟨68608, by decide⟩,⟨68609, by decide⟩,⟨68610, by decide⟩,⟨68611, by decide⟩,⟨68612, by decide⟩,⟨68613, by decide⟩,⟨68614, by decide⟩,⟨68615, by decide⟩,⟨68616, by decide⟩,⟨68617, by decide⟩,⟨68618, by decide⟩]
def part3 : List (Fin 77381) := [⟨68619, by decide⟩,⟨68620, by decide⟩,⟨68621, by decide⟩,⟨68622, by decide⟩,⟨68623, by decide⟩,⟨68624, by decide⟩,⟨68625, by decide⟩,⟨68626, by decide⟩,⟨68627, by decide⟩,⟨68628, by decide⟩,⟨68629, by decide⟩,⟨68630, by decide⟩,⟨68631, by decide⟩,⟨68632, by decide⟩,⟨68633, by decide⟩,⟨68634, by decide⟩]
def part4 : List (Fin 77381) := [⟨68635, by decide⟩,⟨68636, by decide⟩,⟨68637, by decide⟩,⟨68638, by decide⟩,⟨68639, by decide⟩,⟨68640, by decide⟩,⟨68641, by decide⟩,⟨68642, by decide⟩,⟨68643, by decide⟩,⟨68644, by decide⟩,⟨68645, by decide⟩,⟨68646, by decide⟩,⟨68647, by decide⟩,⟨68648, by decide⟩,⟨68649, by decide⟩,⟨68650, by decide⟩]
def part5 : List (Fin 77381) := [⟨68651, by decide⟩,⟨68652, by decide⟩,⟨68653, by decide⟩,⟨68654, by decide⟩,⟨68655, by decide⟩,⟨68656, by decide⟩,⟨68657, by decide⟩,⟨68658, by decide⟩,⟨68659, by decide⟩,⟨68660, by decide⟩,⟨68661, by decide⟩,⟨68662, by decide⟩,⟨68663, by decide⟩,⟨68664, by decide⟩,⟨68665, by decide⟩,⟨68666, by decide⟩]
def part6 : List (Fin 77381) := [⟨68667, by decide⟩,⟨68668, by decide⟩,⟨68669, by decide⟩,⟨68670, by decide⟩,⟨68671, by decide⟩,⟨68672, by decide⟩,⟨68673, by decide⟩,⟨68674, by decide⟩,⟨68675, by decide⟩,⟨68676, by decide⟩,⟨68677, by decide⟩,⟨68678, by decide⟩,⟨68679, by decide⟩,⟨68680, by decide⟩,⟨68681, by decide⟩,⟨68682, by decide⟩]
def part7 : List (Fin 77381) := [⟨68683, by decide⟩,⟨68684, by decide⟩,⟨68685, by decide⟩,⟨68686, by decide⟩,⟨68687, by decide⟩,⟨68688, by decide⟩,⟨68689, by decide⟩,⟨68690, by decide⟩,⟨68691, by decide⟩,⟨68692, by decide⟩,⟨68693, by decide⟩,⟨68694, by decide⟩,⟨68695, by decide⟩,⟨68696, by decide⟩,⟨68697, by decide⟩,⟨68698, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68571 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68571 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68571
