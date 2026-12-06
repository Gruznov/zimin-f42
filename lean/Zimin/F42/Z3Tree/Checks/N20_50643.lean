import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50643`: IDs 50643 … 50770

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50643 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50643
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50643, by decide⟩,⟨50644, by decide⟩,⟨50645, by decide⟩,⟨50646, by decide⟩,⟨50647, by decide⟩,⟨50648, by decide⟩,⟨50649, by decide⟩,⟨50650, by decide⟩,⟨50651, by decide⟩,⟨50652, by decide⟩,⟨50653, by decide⟩,⟨50654, by decide⟩,⟨50655, by decide⟩,⟨50656, by decide⟩,⟨50657, by decide⟩,⟨50658, by decide⟩]
def part1 : List (Fin 77381) := [⟨50659, by decide⟩,⟨50660, by decide⟩,⟨50661, by decide⟩,⟨50662, by decide⟩,⟨50663, by decide⟩,⟨50664, by decide⟩,⟨50665, by decide⟩,⟨50666, by decide⟩,⟨50667, by decide⟩,⟨50668, by decide⟩,⟨50669, by decide⟩,⟨50670, by decide⟩,⟨50671, by decide⟩,⟨50672, by decide⟩,⟨50673, by decide⟩,⟨50674, by decide⟩]
def part2 : List (Fin 77381) := [⟨50675, by decide⟩,⟨50676, by decide⟩,⟨50677, by decide⟩,⟨50678, by decide⟩,⟨50679, by decide⟩,⟨50680, by decide⟩,⟨50681, by decide⟩,⟨50682, by decide⟩,⟨50683, by decide⟩,⟨50684, by decide⟩,⟨50685, by decide⟩,⟨50686, by decide⟩,⟨50687, by decide⟩,⟨50688, by decide⟩,⟨50689, by decide⟩,⟨50690, by decide⟩]
def part3 : List (Fin 77381) := [⟨50691, by decide⟩,⟨50692, by decide⟩,⟨50693, by decide⟩,⟨50694, by decide⟩,⟨50695, by decide⟩,⟨50696, by decide⟩,⟨50697, by decide⟩,⟨50698, by decide⟩,⟨50699, by decide⟩,⟨50700, by decide⟩,⟨50701, by decide⟩,⟨50702, by decide⟩,⟨50703, by decide⟩,⟨50704, by decide⟩,⟨50705, by decide⟩,⟨50706, by decide⟩]
def part4 : List (Fin 77381) := [⟨50707, by decide⟩,⟨50708, by decide⟩,⟨50709, by decide⟩,⟨50710, by decide⟩,⟨50711, by decide⟩,⟨50712, by decide⟩,⟨50713, by decide⟩,⟨50714, by decide⟩,⟨50715, by decide⟩,⟨50716, by decide⟩,⟨50717, by decide⟩,⟨50718, by decide⟩,⟨50719, by decide⟩,⟨50720, by decide⟩,⟨50721, by decide⟩,⟨50722, by decide⟩]
def part5 : List (Fin 77381) := [⟨50723, by decide⟩,⟨50724, by decide⟩,⟨50725, by decide⟩,⟨50726, by decide⟩,⟨50727, by decide⟩,⟨50728, by decide⟩,⟨50729, by decide⟩,⟨50730, by decide⟩,⟨50731, by decide⟩,⟨50732, by decide⟩,⟨50733, by decide⟩,⟨50734, by decide⟩,⟨50735, by decide⟩,⟨50736, by decide⟩,⟨50737, by decide⟩,⟨50738, by decide⟩]
def part6 : List (Fin 77381) := [⟨50739, by decide⟩,⟨50740, by decide⟩,⟨50741, by decide⟩,⟨50742, by decide⟩,⟨50743, by decide⟩,⟨50744, by decide⟩,⟨50745, by decide⟩,⟨50746, by decide⟩,⟨50747, by decide⟩,⟨50748, by decide⟩,⟨50749, by decide⟩,⟨50750, by decide⟩,⟨50751, by decide⟩,⟨50752, by decide⟩,⟨50753, by decide⟩,⟨50754, by decide⟩]
def part7 : List (Fin 77381) := [⟨50755, by decide⟩,⟨50756, by decide⟩,⟨50757, by decide⟩,⟨50758, by decide⟩,⟨50759, by decide⟩,⟨50760, by decide⟩,⟨50761, by decide⟩,⟨50762, by decide⟩,⟨50763, by decide⟩,⟨50764, by decide⟩,⟨50765, by decide⟩,⟨50766, by decide⟩,⟨50767, by decide⟩,⟨50768, by decide⟩,⟨50769, by decide⟩,⟨50770, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50643 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50643 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50643
