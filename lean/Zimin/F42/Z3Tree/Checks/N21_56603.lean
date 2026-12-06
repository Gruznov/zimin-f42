import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56603`: IDs 56603 … 56730

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56603 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56603
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56603, by decide⟩,⟨56604, by decide⟩,⟨56605, by decide⟩,⟨56606, by decide⟩,⟨56607, by decide⟩,⟨56608, by decide⟩,⟨56609, by decide⟩,⟨56610, by decide⟩,⟨56611, by decide⟩,⟨56612, by decide⟩,⟨56613, by decide⟩,⟨56614, by decide⟩,⟨56615, by decide⟩,⟨56616, by decide⟩,⟨56617, by decide⟩,⟨56618, by decide⟩]
def part1 : List (Fin 77381) := [⟨56619, by decide⟩,⟨56620, by decide⟩,⟨56621, by decide⟩,⟨56622, by decide⟩,⟨56623, by decide⟩,⟨56624, by decide⟩,⟨56625, by decide⟩,⟨56626, by decide⟩,⟨56627, by decide⟩,⟨56628, by decide⟩,⟨56629, by decide⟩,⟨56630, by decide⟩,⟨56631, by decide⟩,⟨56632, by decide⟩,⟨56633, by decide⟩,⟨56634, by decide⟩]
def part2 : List (Fin 77381) := [⟨56635, by decide⟩,⟨56636, by decide⟩,⟨56637, by decide⟩,⟨56638, by decide⟩,⟨56639, by decide⟩,⟨56640, by decide⟩,⟨56641, by decide⟩,⟨56642, by decide⟩,⟨56643, by decide⟩,⟨56644, by decide⟩,⟨56645, by decide⟩,⟨56646, by decide⟩,⟨56647, by decide⟩,⟨56648, by decide⟩,⟨56649, by decide⟩,⟨56650, by decide⟩]
def part3 : List (Fin 77381) := [⟨56651, by decide⟩,⟨56652, by decide⟩,⟨56653, by decide⟩,⟨56654, by decide⟩,⟨56655, by decide⟩,⟨56656, by decide⟩,⟨56657, by decide⟩,⟨56658, by decide⟩,⟨56659, by decide⟩,⟨56660, by decide⟩,⟨56661, by decide⟩,⟨56662, by decide⟩,⟨56663, by decide⟩,⟨56664, by decide⟩,⟨56665, by decide⟩,⟨56666, by decide⟩]
def part4 : List (Fin 77381) := [⟨56667, by decide⟩,⟨56668, by decide⟩,⟨56669, by decide⟩,⟨56670, by decide⟩,⟨56671, by decide⟩,⟨56672, by decide⟩,⟨56673, by decide⟩,⟨56674, by decide⟩,⟨56675, by decide⟩,⟨56676, by decide⟩,⟨56677, by decide⟩,⟨56678, by decide⟩,⟨56679, by decide⟩,⟨56680, by decide⟩,⟨56681, by decide⟩,⟨56682, by decide⟩]
def part5 : List (Fin 77381) := [⟨56683, by decide⟩,⟨56684, by decide⟩,⟨56685, by decide⟩,⟨56686, by decide⟩,⟨56687, by decide⟩,⟨56688, by decide⟩,⟨56689, by decide⟩,⟨56690, by decide⟩,⟨56691, by decide⟩,⟨56692, by decide⟩,⟨56693, by decide⟩,⟨56694, by decide⟩,⟨56695, by decide⟩,⟨56696, by decide⟩,⟨56697, by decide⟩,⟨56698, by decide⟩]
def part6 : List (Fin 77381) := [⟨56699, by decide⟩,⟨56700, by decide⟩,⟨56701, by decide⟩,⟨56702, by decide⟩,⟨56703, by decide⟩,⟨56704, by decide⟩,⟨56705, by decide⟩,⟨56706, by decide⟩,⟨56707, by decide⟩,⟨56708, by decide⟩,⟨56709, by decide⟩,⟨56710, by decide⟩,⟨56711, by decide⟩,⟨56712, by decide⟩,⟨56713, by decide⟩,⟨56714, by decide⟩]
def part7 : List (Fin 77381) := [⟨56715, by decide⟩,⟨56716, by decide⟩,⟨56717, by decide⟩,⟨56718, by decide⟩,⟨56719, by decide⟩,⟨56720, by decide⟩,⟨56721, by decide⟩,⟨56722, by decide⟩,⟨56723, by decide⟩,⟨56724, by decide⟩,⟨56725, by decide⟩,⟨56726, by decide⟩,⟨56727, by decide⟩,⟨56728, by decide⟩,⟨56729, by decide⟩,⟨56730, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56603 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56603 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56603
