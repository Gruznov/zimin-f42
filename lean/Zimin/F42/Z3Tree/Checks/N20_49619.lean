import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49619`: IDs 49619 … 49746

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49619 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49619
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49619, by decide⟩,⟨49620, by decide⟩,⟨49621, by decide⟩,⟨49622, by decide⟩,⟨49623, by decide⟩,⟨49624, by decide⟩,⟨49625, by decide⟩,⟨49626, by decide⟩,⟨49627, by decide⟩,⟨49628, by decide⟩,⟨49629, by decide⟩,⟨49630, by decide⟩,⟨49631, by decide⟩,⟨49632, by decide⟩,⟨49633, by decide⟩,⟨49634, by decide⟩]
def part1 : List (Fin 77381) := [⟨49635, by decide⟩,⟨49636, by decide⟩,⟨49637, by decide⟩,⟨49638, by decide⟩,⟨49639, by decide⟩,⟨49640, by decide⟩,⟨49641, by decide⟩,⟨49642, by decide⟩,⟨49643, by decide⟩,⟨49644, by decide⟩,⟨49645, by decide⟩,⟨49646, by decide⟩,⟨49647, by decide⟩,⟨49648, by decide⟩,⟨49649, by decide⟩,⟨49650, by decide⟩]
def part2 : List (Fin 77381) := [⟨49651, by decide⟩,⟨49652, by decide⟩,⟨49653, by decide⟩,⟨49654, by decide⟩,⟨49655, by decide⟩,⟨49656, by decide⟩,⟨49657, by decide⟩,⟨49658, by decide⟩,⟨49659, by decide⟩,⟨49660, by decide⟩,⟨49661, by decide⟩,⟨49662, by decide⟩,⟨49663, by decide⟩,⟨49664, by decide⟩,⟨49665, by decide⟩,⟨49666, by decide⟩]
def part3 : List (Fin 77381) := [⟨49667, by decide⟩,⟨49668, by decide⟩,⟨49669, by decide⟩,⟨49670, by decide⟩,⟨49671, by decide⟩,⟨49672, by decide⟩,⟨49673, by decide⟩,⟨49674, by decide⟩,⟨49675, by decide⟩,⟨49676, by decide⟩,⟨49677, by decide⟩,⟨49678, by decide⟩,⟨49679, by decide⟩,⟨49680, by decide⟩,⟨49681, by decide⟩,⟨49682, by decide⟩]
def part4 : List (Fin 77381) := [⟨49683, by decide⟩,⟨49684, by decide⟩,⟨49685, by decide⟩,⟨49686, by decide⟩,⟨49687, by decide⟩,⟨49688, by decide⟩,⟨49689, by decide⟩,⟨49690, by decide⟩,⟨49691, by decide⟩,⟨49692, by decide⟩,⟨49693, by decide⟩,⟨49694, by decide⟩,⟨49695, by decide⟩,⟨49696, by decide⟩,⟨49697, by decide⟩,⟨49698, by decide⟩]
def part5 : List (Fin 77381) := [⟨49699, by decide⟩,⟨49700, by decide⟩,⟨49701, by decide⟩,⟨49702, by decide⟩,⟨49703, by decide⟩,⟨49704, by decide⟩,⟨49705, by decide⟩,⟨49706, by decide⟩,⟨49707, by decide⟩,⟨49708, by decide⟩,⟨49709, by decide⟩,⟨49710, by decide⟩,⟨49711, by decide⟩,⟨49712, by decide⟩,⟨49713, by decide⟩,⟨49714, by decide⟩]
def part6 : List (Fin 77381) := [⟨49715, by decide⟩,⟨49716, by decide⟩,⟨49717, by decide⟩,⟨49718, by decide⟩,⟨49719, by decide⟩,⟨49720, by decide⟩,⟨49721, by decide⟩,⟨49722, by decide⟩,⟨49723, by decide⟩,⟨49724, by decide⟩,⟨49725, by decide⟩,⟨49726, by decide⟩,⟨49727, by decide⟩,⟨49728, by decide⟩,⟨49729, by decide⟩,⟨49730, by decide⟩]
def part7 : List (Fin 77381) := [⟨49731, by decide⟩,⟨49732, by decide⟩,⟨49733, by decide⟩,⟨49734, by decide⟩,⟨49735, by decide⟩,⟨49736, by decide⟩,⟨49737, by decide⟩,⟨49738, by decide⟩,⟨49739, by decide⟩,⟨49740, by decide⟩,⟨49741, by decide⟩,⟨49742, by decide⟩,⟨49743, by decide⟩,⟨49744, by decide⟩,⟨49745, by decide⟩,⟨49746, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49619 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49619 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49619
