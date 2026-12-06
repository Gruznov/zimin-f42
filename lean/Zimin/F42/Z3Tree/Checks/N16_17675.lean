import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17675`: IDs 17675 … 17802

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17675 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17675
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17675, by decide⟩,⟨17676, by decide⟩,⟨17677, by decide⟩,⟨17678, by decide⟩,⟨17679, by decide⟩,⟨17680, by decide⟩,⟨17681, by decide⟩,⟨17682, by decide⟩,⟨17683, by decide⟩,⟨17684, by decide⟩,⟨17685, by decide⟩,⟨17686, by decide⟩,⟨17687, by decide⟩,⟨17688, by decide⟩,⟨17689, by decide⟩,⟨17690, by decide⟩]
def part1 : List (Fin 77381) := [⟨17691, by decide⟩,⟨17692, by decide⟩,⟨17693, by decide⟩,⟨17694, by decide⟩,⟨17695, by decide⟩,⟨17696, by decide⟩,⟨17697, by decide⟩,⟨17698, by decide⟩,⟨17699, by decide⟩,⟨17700, by decide⟩,⟨17701, by decide⟩,⟨17702, by decide⟩,⟨17703, by decide⟩,⟨17704, by decide⟩,⟨17705, by decide⟩,⟨17706, by decide⟩]
def part2 : List (Fin 77381) := [⟨17707, by decide⟩,⟨17708, by decide⟩,⟨17709, by decide⟩,⟨17710, by decide⟩,⟨17711, by decide⟩,⟨17712, by decide⟩,⟨17713, by decide⟩,⟨17714, by decide⟩,⟨17715, by decide⟩,⟨17716, by decide⟩,⟨17717, by decide⟩,⟨17718, by decide⟩,⟨17719, by decide⟩,⟨17720, by decide⟩,⟨17721, by decide⟩,⟨17722, by decide⟩]
def part3 : List (Fin 77381) := [⟨17723, by decide⟩,⟨17724, by decide⟩,⟨17725, by decide⟩,⟨17726, by decide⟩,⟨17727, by decide⟩,⟨17728, by decide⟩,⟨17729, by decide⟩,⟨17730, by decide⟩,⟨17731, by decide⟩,⟨17732, by decide⟩,⟨17733, by decide⟩,⟨17734, by decide⟩,⟨17735, by decide⟩,⟨17736, by decide⟩,⟨17737, by decide⟩,⟨17738, by decide⟩]
def part4 : List (Fin 77381) := [⟨17739, by decide⟩,⟨17740, by decide⟩,⟨17741, by decide⟩,⟨17742, by decide⟩,⟨17743, by decide⟩,⟨17744, by decide⟩,⟨17745, by decide⟩,⟨17746, by decide⟩,⟨17747, by decide⟩,⟨17748, by decide⟩,⟨17749, by decide⟩,⟨17750, by decide⟩,⟨17751, by decide⟩,⟨17752, by decide⟩,⟨17753, by decide⟩,⟨17754, by decide⟩]
def part5 : List (Fin 77381) := [⟨17755, by decide⟩,⟨17756, by decide⟩,⟨17757, by decide⟩,⟨17758, by decide⟩,⟨17759, by decide⟩,⟨17760, by decide⟩,⟨17761, by decide⟩,⟨17762, by decide⟩,⟨17763, by decide⟩,⟨17764, by decide⟩,⟨17765, by decide⟩,⟨17766, by decide⟩,⟨17767, by decide⟩,⟨17768, by decide⟩,⟨17769, by decide⟩,⟨17770, by decide⟩]
def part6 : List (Fin 77381) := [⟨17771, by decide⟩,⟨17772, by decide⟩,⟨17773, by decide⟩,⟨17774, by decide⟩,⟨17775, by decide⟩,⟨17776, by decide⟩,⟨17777, by decide⟩,⟨17778, by decide⟩,⟨17779, by decide⟩,⟨17780, by decide⟩,⟨17781, by decide⟩,⟨17782, by decide⟩,⟨17783, by decide⟩,⟨17784, by decide⟩,⟨17785, by decide⟩,⟨17786, by decide⟩]
def part7 : List (Fin 77381) := [⟨17787, by decide⟩,⟨17788, by decide⟩,⟨17789, by decide⟩,⟨17790, by decide⟩,⟨17791, by decide⟩,⟨17792, by decide⟩,⟨17793, by decide⟩,⟨17794, by decide⟩,⟨17795, by decide⟩,⟨17796, by decide⟩,⟨17797, by decide⟩,⟨17798, by decide⟩,⟨17799, by decide⟩,⟨17800, by decide⟩,⟨17801, by decide⟩,⟨17802, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17675 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17675 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17675
