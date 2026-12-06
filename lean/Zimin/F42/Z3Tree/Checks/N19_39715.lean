import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39715`: IDs 39715 … 39842

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39715 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39715
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39715, by decide⟩,⟨39716, by decide⟩,⟨39717, by decide⟩,⟨39718, by decide⟩,⟨39719, by decide⟩,⟨39720, by decide⟩,⟨39721, by decide⟩,⟨39722, by decide⟩,⟨39723, by decide⟩,⟨39724, by decide⟩,⟨39725, by decide⟩,⟨39726, by decide⟩,⟨39727, by decide⟩,⟨39728, by decide⟩,⟨39729, by decide⟩,⟨39730, by decide⟩]
def part1 : List (Fin 77381) := [⟨39731, by decide⟩,⟨39732, by decide⟩,⟨39733, by decide⟩,⟨39734, by decide⟩,⟨39735, by decide⟩,⟨39736, by decide⟩,⟨39737, by decide⟩,⟨39738, by decide⟩,⟨39739, by decide⟩,⟨39740, by decide⟩,⟨39741, by decide⟩,⟨39742, by decide⟩,⟨39743, by decide⟩,⟨39744, by decide⟩,⟨39745, by decide⟩,⟨39746, by decide⟩]
def part2 : List (Fin 77381) := [⟨39747, by decide⟩,⟨39748, by decide⟩,⟨39749, by decide⟩,⟨39750, by decide⟩,⟨39751, by decide⟩,⟨39752, by decide⟩,⟨39753, by decide⟩,⟨39754, by decide⟩,⟨39755, by decide⟩,⟨39756, by decide⟩,⟨39757, by decide⟩,⟨39758, by decide⟩,⟨39759, by decide⟩,⟨39760, by decide⟩,⟨39761, by decide⟩,⟨39762, by decide⟩]
def part3 : List (Fin 77381) := [⟨39763, by decide⟩,⟨39764, by decide⟩,⟨39765, by decide⟩,⟨39766, by decide⟩,⟨39767, by decide⟩,⟨39768, by decide⟩,⟨39769, by decide⟩,⟨39770, by decide⟩,⟨39771, by decide⟩,⟨39772, by decide⟩,⟨39773, by decide⟩,⟨39774, by decide⟩,⟨39775, by decide⟩,⟨39776, by decide⟩,⟨39777, by decide⟩,⟨39778, by decide⟩]
def part4 : List (Fin 77381) := [⟨39779, by decide⟩,⟨39780, by decide⟩,⟨39781, by decide⟩,⟨39782, by decide⟩,⟨39783, by decide⟩,⟨39784, by decide⟩,⟨39785, by decide⟩,⟨39786, by decide⟩,⟨39787, by decide⟩,⟨39788, by decide⟩,⟨39789, by decide⟩,⟨39790, by decide⟩,⟨39791, by decide⟩,⟨39792, by decide⟩,⟨39793, by decide⟩,⟨39794, by decide⟩]
def part5 : List (Fin 77381) := [⟨39795, by decide⟩,⟨39796, by decide⟩,⟨39797, by decide⟩,⟨39798, by decide⟩,⟨39799, by decide⟩,⟨39800, by decide⟩,⟨39801, by decide⟩,⟨39802, by decide⟩,⟨39803, by decide⟩,⟨39804, by decide⟩,⟨39805, by decide⟩,⟨39806, by decide⟩,⟨39807, by decide⟩,⟨39808, by decide⟩,⟨39809, by decide⟩,⟨39810, by decide⟩]
def part6 : List (Fin 77381) := [⟨39811, by decide⟩,⟨39812, by decide⟩,⟨39813, by decide⟩,⟨39814, by decide⟩,⟨39815, by decide⟩,⟨39816, by decide⟩,⟨39817, by decide⟩,⟨39818, by decide⟩,⟨39819, by decide⟩,⟨39820, by decide⟩,⟨39821, by decide⟩,⟨39822, by decide⟩,⟨39823, by decide⟩,⟨39824, by decide⟩,⟨39825, by decide⟩,⟨39826, by decide⟩]
def part7 : List (Fin 77381) := [⟨39827, by decide⟩,⟨39828, by decide⟩,⟨39829, by decide⟩,⟨39830, by decide⟩,⟨39831, by decide⟩,⟨39832, by decide⟩,⟨39833, by decide⟩,⟨39834, by decide⟩,⟨39835, by decide⟩,⟨39836, by decide⟩,⟨39837, by decide⟩,⟨39838, by decide⟩,⟨39839, by decide⟩,⟨39840, by decide⟩,⟨39841, by decide⟩,⟨39842, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39715 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39715 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39715
