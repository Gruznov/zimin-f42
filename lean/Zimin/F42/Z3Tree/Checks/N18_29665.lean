import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29665`: IDs 29665 … 29792

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29665 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29665
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29665, by decide⟩,⟨29666, by decide⟩,⟨29667, by decide⟩,⟨29668, by decide⟩,⟨29669, by decide⟩,⟨29670, by decide⟩,⟨29671, by decide⟩,⟨29672, by decide⟩,⟨29673, by decide⟩,⟨29674, by decide⟩,⟨29675, by decide⟩,⟨29676, by decide⟩,⟨29677, by decide⟩,⟨29678, by decide⟩,⟨29679, by decide⟩,⟨29680, by decide⟩]
def part1 : List (Fin 77381) := [⟨29681, by decide⟩,⟨29682, by decide⟩,⟨29683, by decide⟩,⟨29684, by decide⟩,⟨29685, by decide⟩,⟨29686, by decide⟩,⟨29687, by decide⟩,⟨29688, by decide⟩,⟨29689, by decide⟩,⟨29690, by decide⟩,⟨29691, by decide⟩,⟨29692, by decide⟩,⟨29693, by decide⟩,⟨29694, by decide⟩,⟨29695, by decide⟩,⟨29696, by decide⟩]
def part2 : List (Fin 77381) := [⟨29697, by decide⟩,⟨29698, by decide⟩,⟨29699, by decide⟩,⟨29700, by decide⟩,⟨29701, by decide⟩,⟨29702, by decide⟩,⟨29703, by decide⟩,⟨29704, by decide⟩,⟨29705, by decide⟩,⟨29706, by decide⟩,⟨29707, by decide⟩,⟨29708, by decide⟩,⟨29709, by decide⟩,⟨29710, by decide⟩,⟨29711, by decide⟩,⟨29712, by decide⟩]
def part3 : List (Fin 77381) := [⟨29713, by decide⟩,⟨29714, by decide⟩,⟨29715, by decide⟩,⟨29716, by decide⟩,⟨29717, by decide⟩,⟨29718, by decide⟩,⟨29719, by decide⟩,⟨29720, by decide⟩,⟨29721, by decide⟩,⟨29722, by decide⟩,⟨29723, by decide⟩,⟨29724, by decide⟩,⟨29725, by decide⟩,⟨29726, by decide⟩,⟨29727, by decide⟩,⟨29728, by decide⟩]
def part4 : List (Fin 77381) := [⟨29729, by decide⟩,⟨29730, by decide⟩,⟨29731, by decide⟩,⟨29732, by decide⟩,⟨29733, by decide⟩,⟨29734, by decide⟩,⟨29735, by decide⟩,⟨29736, by decide⟩,⟨29737, by decide⟩,⟨29738, by decide⟩,⟨29739, by decide⟩,⟨29740, by decide⟩,⟨29741, by decide⟩,⟨29742, by decide⟩,⟨29743, by decide⟩,⟨29744, by decide⟩]
def part5 : List (Fin 77381) := [⟨29745, by decide⟩,⟨29746, by decide⟩,⟨29747, by decide⟩,⟨29748, by decide⟩,⟨29749, by decide⟩,⟨29750, by decide⟩,⟨29751, by decide⟩,⟨29752, by decide⟩,⟨29753, by decide⟩,⟨29754, by decide⟩,⟨29755, by decide⟩,⟨29756, by decide⟩,⟨29757, by decide⟩,⟨29758, by decide⟩,⟨29759, by decide⟩,⟨29760, by decide⟩]
def part6 : List (Fin 77381) := [⟨29761, by decide⟩,⟨29762, by decide⟩,⟨29763, by decide⟩,⟨29764, by decide⟩,⟨29765, by decide⟩,⟨29766, by decide⟩,⟨29767, by decide⟩,⟨29768, by decide⟩,⟨29769, by decide⟩,⟨29770, by decide⟩,⟨29771, by decide⟩,⟨29772, by decide⟩,⟨29773, by decide⟩,⟨29774, by decide⟩,⟨29775, by decide⟩,⟨29776, by decide⟩]
def part7 : List (Fin 77381) := [⟨29777, by decide⟩,⟨29778, by decide⟩,⟨29779, by decide⟩,⟨29780, by decide⟩,⟨29781, by decide⟩,⟨29782, by decide⟩,⟨29783, by decide⟩,⟨29784, by decide⟩,⟨29785, by decide⟩,⟨29786, by decide⟩,⟨29787, by decide⟩,⟨29788, by decide⟩,⟨29789, by decide⟩,⟨29790, by decide⟩,⟨29791, by decide⟩,⟨29792, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29665 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29665 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29665
