import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58651`: IDs 58651 … 58778

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58651 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58651
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58651, by decide⟩,⟨58652, by decide⟩,⟨58653, by decide⟩,⟨58654, by decide⟩,⟨58655, by decide⟩,⟨58656, by decide⟩,⟨58657, by decide⟩,⟨58658, by decide⟩,⟨58659, by decide⟩,⟨58660, by decide⟩,⟨58661, by decide⟩,⟨58662, by decide⟩,⟨58663, by decide⟩,⟨58664, by decide⟩,⟨58665, by decide⟩,⟨58666, by decide⟩]
def part1 : List (Fin 77381) := [⟨58667, by decide⟩,⟨58668, by decide⟩,⟨58669, by decide⟩,⟨58670, by decide⟩,⟨58671, by decide⟩,⟨58672, by decide⟩,⟨58673, by decide⟩,⟨58674, by decide⟩,⟨58675, by decide⟩,⟨58676, by decide⟩,⟨58677, by decide⟩,⟨58678, by decide⟩,⟨58679, by decide⟩,⟨58680, by decide⟩,⟨58681, by decide⟩,⟨58682, by decide⟩]
def part2 : List (Fin 77381) := [⟨58683, by decide⟩,⟨58684, by decide⟩,⟨58685, by decide⟩,⟨58686, by decide⟩,⟨58687, by decide⟩,⟨58688, by decide⟩,⟨58689, by decide⟩,⟨58690, by decide⟩,⟨58691, by decide⟩,⟨58692, by decide⟩,⟨58693, by decide⟩,⟨58694, by decide⟩,⟨58695, by decide⟩,⟨58696, by decide⟩,⟨58697, by decide⟩,⟨58698, by decide⟩]
def part3 : List (Fin 77381) := [⟨58699, by decide⟩,⟨58700, by decide⟩,⟨58701, by decide⟩,⟨58702, by decide⟩,⟨58703, by decide⟩,⟨58704, by decide⟩,⟨58705, by decide⟩,⟨58706, by decide⟩,⟨58707, by decide⟩,⟨58708, by decide⟩,⟨58709, by decide⟩,⟨58710, by decide⟩,⟨58711, by decide⟩,⟨58712, by decide⟩,⟨58713, by decide⟩,⟨58714, by decide⟩]
def part4 : List (Fin 77381) := [⟨58715, by decide⟩,⟨58716, by decide⟩,⟨58717, by decide⟩,⟨58718, by decide⟩,⟨58719, by decide⟩,⟨58720, by decide⟩,⟨58721, by decide⟩,⟨58722, by decide⟩,⟨58723, by decide⟩,⟨58724, by decide⟩,⟨58725, by decide⟩,⟨58726, by decide⟩,⟨58727, by decide⟩,⟨58728, by decide⟩,⟨58729, by decide⟩,⟨58730, by decide⟩]
def part5 : List (Fin 77381) := [⟨58731, by decide⟩,⟨58732, by decide⟩,⟨58733, by decide⟩,⟨58734, by decide⟩,⟨58735, by decide⟩,⟨58736, by decide⟩,⟨58737, by decide⟩,⟨58738, by decide⟩,⟨58739, by decide⟩,⟨58740, by decide⟩,⟨58741, by decide⟩,⟨58742, by decide⟩,⟨58743, by decide⟩,⟨58744, by decide⟩,⟨58745, by decide⟩,⟨58746, by decide⟩]
def part6 : List (Fin 77381) := [⟨58747, by decide⟩,⟨58748, by decide⟩,⟨58749, by decide⟩,⟨58750, by decide⟩,⟨58751, by decide⟩,⟨58752, by decide⟩,⟨58753, by decide⟩,⟨58754, by decide⟩,⟨58755, by decide⟩,⟨58756, by decide⟩,⟨58757, by decide⟩,⟨58758, by decide⟩,⟨58759, by decide⟩,⟨58760, by decide⟩,⟨58761, by decide⟩,⟨58762, by decide⟩]
def part7 : List (Fin 77381) := [⟨58763, by decide⟩,⟨58764, by decide⟩,⟨58765, by decide⟩,⟨58766, by decide⟩,⟨58767, by decide⟩,⟨58768, by decide⟩,⟨58769, by decide⟩,⟨58770, by decide⟩,⟨58771, by decide⟩,⟨58772, by decide⟩,⟨58773, by decide⟩,⟨58774, by decide⟩,⟨58775, by decide⟩,⟨58776, by decide⟩,⟨58777, by decide⟩,⟨58778, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58651 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58651 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58651
