import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11671`: IDs 11671 … 11798

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11671 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11671
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11671, by decide⟩,⟨11672, by decide⟩,⟨11673, by decide⟩,⟨11674, by decide⟩,⟨11675, by decide⟩,⟨11676, by decide⟩,⟨11677, by decide⟩,⟨11678, by decide⟩,⟨11679, by decide⟩,⟨11680, by decide⟩,⟨11681, by decide⟩,⟨11682, by decide⟩,⟨11683, by decide⟩,⟨11684, by decide⟩,⟨11685, by decide⟩,⟨11686, by decide⟩]
def part1 : List (Fin 77381) := [⟨11687, by decide⟩,⟨11688, by decide⟩,⟨11689, by decide⟩,⟨11690, by decide⟩,⟨11691, by decide⟩,⟨11692, by decide⟩,⟨11693, by decide⟩,⟨11694, by decide⟩,⟨11695, by decide⟩,⟨11696, by decide⟩,⟨11697, by decide⟩,⟨11698, by decide⟩,⟨11699, by decide⟩,⟨11700, by decide⟩,⟨11701, by decide⟩,⟨11702, by decide⟩]
def part2 : List (Fin 77381) := [⟨11703, by decide⟩,⟨11704, by decide⟩,⟨11705, by decide⟩,⟨11706, by decide⟩,⟨11707, by decide⟩,⟨11708, by decide⟩,⟨11709, by decide⟩,⟨11710, by decide⟩,⟨11711, by decide⟩,⟨11712, by decide⟩,⟨11713, by decide⟩,⟨11714, by decide⟩,⟨11715, by decide⟩,⟨11716, by decide⟩,⟨11717, by decide⟩,⟨11718, by decide⟩]
def part3 : List (Fin 77381) := [⟨11719, by decide⟩,⟨11720, by decide⟩,⟨11721, by decide⟩,⟨11722, by decide⟩,⟨11723, by decide⟩,⟨11724, by decide⟩,⟨11725, by decide⟩,⟨11726, by decide⟩,⟨11727, by decide⟩,⟨11728, by decide⟩,⟨11729, by decide⟩,⟨11730, by decide⟩,⟨11731, by decide⟩,⟨11732, by decide⟩,⟨11733, by decide⟩,⟨11734, by decide⟩]
def part4 : List (Fin 77381) := [⟨11735, by decide⟩,⟨11736, by decide⟩,⟨11737, by decide⟩,⟨11738, by decide⟩,⟨11739, by decide⟩,⟨11740, by decide⟩,⟨11741, by decide⟩,⟨11742, by decide⟩,⟨11743, by decide⟩,⟨11744, by decide⟩,⟨11745, by decide⟩,⟨11746, by decide⟩,⟨11747, by decide⟩,⟨11748, by decide⟩,⟨11749, by decide⟩,⟨11750, by decide⟩]
def part5 : List (Fin 77381) := [⟨11751, by decide⟩,⟨11752, by decide⟩,⟨11753, by decide⟩,⟨11754, by decide⟩,⟨11755, by decide⟩,⟨11756, by decide⟩,⟨11757, by decide⟩,⟨11758, by decide⟩,⟨11759, by decide⟩,⟨11760, by decide⟩,⟨11761, by decide⟩,⟨11762, by decide⟩,⟨11763, by decide⟩,⟨11764, by decide⟩,⟨11765, by decide⟩,⟨11766, by decide⟩]
def part6 : List (Fin 77381) := [⟨11767, by decide⟩,⟨11768, by decide⟩,⟨11769, by decide⟩,⟨11770, by decide⟩,⟨11771, by decide⟩,⟨11772, by decide⟩,⟨11773, by decide⟩,⟨11774, by decide⟩,⟨11775, by decide⟩,⟨11776, by decide⟩,⟨11777, by decide⟩,⟨11778, by decide⟩,⟨11779, by decide⟩,⟨11780, by decide⟩,⟨11781, by decide⟩,⟨11782, by decide⟩]
def part7 : List (Fin 77381) := [⟨11783, by decide⟩,⟨11784, by decide⟩,⟨11785, by decide⟩,⟨11786, by decide⟩,⟨11787, by decide⟩,⟨11788, by decide⟩,⟨11789, by decide⟩,⟨11790, by decide⟩,⟨11791, by decide⟩,⟨11792, by decide⟩,⟨11793, by decide⟩,⟨11794, by decide⟩,⟨11795, by decide⟩,⟨11796, by decide⟩,⟨11797, by decide⟩,⟨11798, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11671 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11671 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11671
