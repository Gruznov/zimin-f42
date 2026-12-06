import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60699`: IDs 60699 … 60826

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60699 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60699
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60699, by decide⟩,⟨60700, by decide⟩,⟨60701, by decide⟩,⟨60702, by decide⟩,⟨60703, by decide⟩,⟨60704, by decide⟩,⟨60705, by decide⟩,⟨60706, by decide⟩,⟨60707, by decide⟩,⟨60708, by decide⟩,⟨60709, by decide⟩,⟨60710, by decide⟩,⟨60711, by decide⟩,⟨60712, by decide⟩,⟨60713, by decide⟩,⟨60714, by decide⟩]
def part1 : List (Fin 77381) := [⟨60715, by decide⟩,⟨60716, by decide⟩,⟨60717, by decide⟩,⟨60718, by decide⟩,⟨60719, by decide⟩,⟨60720, by decide⟩,⟨60721, by decide⟩,⟨60722, by decide⟩,⟨60723, by decide⟩,⟨60724, by decide⟩,⟨60725, by decide⟩,⟨60726, by decide⟩,⟨60727, by decide⟩,⟨60728, by decide⟩,⟨60729, by decide⟩,⟨60730, by decide⟩]
def part2 : List (Fin 77381) := [⟨60731, by decide⟩,⟨60732, by decide⟩,⟨60733, by decide⟩,⟨60734, by decide⟩,⟨60735, by decide⟩,⟨60736, by decide⟩,⟨60737, by decide⟩,⟨60738, by decide⟩,⟨60739, by decide⟩,⟨60740, by decide⟩,⟨60741, by decide⟩,⟨60742, by decide⟩,⟨60743, by decide⟩,⟨60744, by decide⟩,⟨60745, by decide⟩,⟨60746, by decide⟩]
def part3 : List (Fin 77381) := [⟨60747, by decide⟩,⟨60748, by decide⟩,⟨60749, by decide⟩,⟨60750, by decide⟩,⟨60751, by decide⟩,⟨60752, by decide⟩,⟨60753, by decide⟩,⟨60754, by decide⟩,⟨60755, by decide⟩,⟨60756, by decide⟩,⟨60757, by decide⟩,⟨60758, by decide⟩,⟨60759, by decide⟩,⟨60760, by decide⟩,⟨60761, by decide⟩,⟨60762, by decide⟩]
def part4 : List (Fin 77381) := [⟨60763, by decide⟩,⟨60764, by decide⟩,⟨60765, by decide⟩,⟨60766, by decide⟩,⟨60767, by decide⟩,⟨60768, by decide⟩,⟨60769, by decide⟩,⟨60770, by decide⟩,⟨60771, by decide⟩,⟨60772, by decide⟩,⟨60773, by decide⟩,⟨60774, by decide⟩,⟨60775, by decide⟩,⟨60776, by decide⟩,⟨60777, by decide⟩,⟨60778, by decide⟩]
def part5 : List (Fin 77381) := [⟨60779, by decide⟩,⟨60780, by decide⟩,⟨60781, by decide⟩,⟨60782, by decide⟩,⟨60783, by decide⟩,⟨60784, by decide⟩,⟨60785, by decide⟩,⟨60786, by decide⟩,⟨60787, by decide⟩,⟨60788, by decide⟩,⟨60789, by decide⟩,⟨60790, by decide⟩,⟨60791, by decide⟩,⟨60792, by decide⟩,⟨60793, by decide⟩,⟨60794, by decide⟩]
def part6 : List (Fin 77381) := [⟨60795, by decide⟩,⟨60796, by decide⟩,⟨60797, by decide⟩,⟨60798, by decide⟩,⟨60799, by decide⟩,⟨60800, by decide⟩,⟨60801, by decide⟩,⟨60802, by decide⟩,⟨60803, by decide⟩,⟨60804, by decide⟩,⟨60805, by decide⟩,⟨60806, by decide⟩,⟨60807, by decide⟩,⟨60808, by decide⟩,⟨60809, by decide⟩,⟨60810, by decide⟩]
def part7 : List (Fin 77381) := [⟨60811, by decide⟩,⟨60812, by decide⟩,⟨60813, by decide⟩,⟨60814, by decide⟩,⟨60815, by decide⟩,⟨60816, by decide⟩,⟨60817, by decide⟩,⟨60818, by decide⟩,⟨60819, by decide⟩,⟨60820, by decide⟩,⟨60821, by decide⟩,⟨60822, by decide⟩,⟨60823, by decide⟩,⟨60824, by decide⟩,⟨60825, by decide⟩,⟨60826, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60699 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60699 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60699
