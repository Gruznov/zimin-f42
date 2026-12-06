import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48723`: IDs 48723 … 48850

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48723 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48723
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48723, by decide⟩,⟨48724, by decide⟩,⟨48725, by decide⟩,⟨48726, by decide⟩,⟨48727, by decide⟩,⟨48728, by decide⟩,⟨48729, by decide⟩,⟨48730, by decide⟩,⟨48731, by decide⟩,⟨48732, by decide⟩,⟨48733, by decide⟩,⟨48734, by decide⟩,⟨48735, by decide⟩,⟨48736, by decide⟩,⟨48737, by decide⟩,⟨48738, by decide⟩]
def part1 : List (Fin 77381) := [⟨48739, by decide⟩,⟨48740, by decide⟩,⟨48741, by decide⟩,⟨48742, by decide⟩,⟨48743, by decide⟩,⟨48744, by decide⟩,⟨48745, by decide⟩,⟨48746, by decide⟩,⟨48747, by decide⟩,⟨48748, by decide⟩,⟨48749, by decide⟩,⟨48750, by decide⟩,⟨48751, by decide⟩,⟨48752, by decide⟩,⟨48753, by decide⟩,⟨48754, by decide⟩]
def part2 : List (Fin 77381) := [⟨48755, by decide⟩,⟨48756, by decide⟩,⟨48757, by decide⟩,⟨48758, by decide⟩,⟨48759, by decide⟩,⟨48760, by decide⟩,⟨48761, by decide⟩,⟨48762, by decide⟩,⟨48763, by decide⟩,⟨48764, by decide⟩,⟨48765, by decide⟩,⟨48766, by decide⟩,⟨48767, by decide⟩,⟨48768, by decide⟩,⟨48769, by decide⟩,⟨48770, by decide⟩]
def part3 : List (Fin 77381) := [⟨48771, by decide⟩,⟨48772, by decide⟩,⟨48773, by decide⟩,⟨48774, by decide⟩,⟨48775, by decide⟩,⟨48776, by decide⟩,⟨48777, by decide⟩,⟨48778, by decide⟩,⟨48779, by decide⟩,⟨48780, by decide⟩,⟨48781, by decide⟩,⟨48782, by decide⟩,⟨48783, by decide⟩,⟨48784, by decide⟩,⟨48785, by decide⟩,⟨48786, by decide⟩]
def part4 : List (Fin 77381) := [⟨48787, by decide⟩,⟨48788, by decide⟩,⟨48789, by decide⟩,⟨48790, by decide⟩,⟨48791, by decide⟩,⟨48792, by decide⟩,⟨48793, by decide⟩,⟨48794, by decide⟩,⟨48795, by decide⟩,⟨48796, by decide⟩,⟨48797, by decide⟩,⟨48798, by decide⟩,⟨48799, by decide⟩,⟨48800, by decide⟩,⟨48801, by decide⟩,⟨48802, by decide⟩]
def part5 : List (Fin 77381) := [⟨48803, by decide⟩,⟨48804, by decide⟩,⟨48805, by decide⟩,⟨48806, by decide⟩,⟨48807, by decide⟩,⟨48808, by decide⟩,⟨48809, by decide⟩,⟨48810, by decide⟩,⟨48811, by decide⟩,⟨48812, by decide⟩,⟨48813, by decide⟩,⟨48814, by decide⟩,⟨48815, by decide⟩,⟨48816, by decide⟩,⟨48817, by decide⟩,⟨48818, by decide⟩]
def part6 : List (Fin 77381) := [⟨48819, by decide⟩,⟨48820, by decide⟩,⟨48821, by decide⟩,⟨48822, by decide⟩,⟨48823, by decide⟩,⟨48824, by decide⟩,⟨48825, by decide⟩,⟨48826, by decide⟩,⟨48827, by decide⟩,⟨48828, by decide⟩,⟨48829, by decide⟩,⟨48830, by decide⟩,⟨48831, by decide⟩,⟨48832, by decide⟩,⟨48833, by decide⟩,⟨48834, by decide⟩]
def part7 : List (Fin 77381) := [⟨48835, by decide⟩,⟨48836, by decide⟩,⟨48837, by decide⟩,⟨48838, by decide⟩,⟨48839, by decide⟩,⟨48840, by decide⟩,⟨48841, by decide⟩,⟨48842, by decide⟩,⟨48843, by decide⟩,⟨48844, by decide⟩,⟨48845, by decide⟩,⟨48846, by decide⟩,⟨48847, by decide⟩,⟨48848, by decide⟩,⟨48849, by decide⟩,⟨48850, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48723 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48723 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48723
