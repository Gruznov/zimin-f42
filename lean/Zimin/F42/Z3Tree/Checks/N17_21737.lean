import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_21737`: IDs 21737 … 21864

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21737 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_21737
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21737, by decide⟩,⟨21738, by decide⟩,⟨21739, by decide⟩,⟨21740, by decide⟩,⟨21741, by decide⟩,⟨21742, by decide⟩,⟨21743, by decide⟩,⟨21744, by decide⟩,⟨21745, by decide⟩,⟨21746, by decide⟩,⟨21747, by decide⟩,⟨21748, by decide⟩,⟨21749, by decide⟩,⟨21750, by decide⟩,⟨21751, by decide⟩,⟨21752, by decide⟩]
def part1 : List (Fin 77381) := [⟨21753, by decide⟩,⟨21754, by decide⟩,⟨21755, by decide⟩,⟨21756, by decide⟩,⟨21757, by decide⟩,⟨21758, by decide⟩,⟨21759, by decide⟩,⟨21760, by decide⟩,⟨21761, by decide⟩,⟨21762, by decide⟩,⟨21763, by decide⟩,⟨21764, by decide⟩,⟨21765, by decide⟩,⟨21766, by decide⟩,⟨21767, by decide⟩,⟨21768, by decide⟩]
def part2 : List (Fin 77381) := [⟨21769, by decide⟩,⟨21770, by decide⟩,⟨21771, by decide⟩,⟨21772, by decide⟩,⟨21773, by decide⟩,⟨21774, by decide⟩,⟨21775, by decide⟩,⟨21776, by decide⟩,⟨21777, by decide⟩,⟨21778, by decide⟩,⟨21779, by decide⟩,⟨21780, by decide⟩,⟨21781, by decide⟩,⟨21782, by decide⟩,⟨21783, by decide⟩,⟨21784, by decide⟩]
def part3 : List (Fin 77381) := [⟨21785, by decide⟩,⟨21786, by decide⟩,⟨21787, by decide⟩,⟨21788, by decide⟩,⟨21789, by decide⟩,⟨21790, by decide⟩,⟨21791, by decide⟩,⟨21792, by decide⟩,⟨21793, by decide⟩,⟨21794, by decide⟩,⟨21795, by decide⟩,⟨21796, by decide⟩,⟨21797, by decide⟩,⟨21798, by decide⟩,⟨21799, by decide⟩,⟨21800, by decide⟩]
def part4 : List (Fin 77381) := [⟨21801, by decide⟩,⟨21802, by decide⟩,⟨21803, by decide⟩,⟨21804, by decide⟩,⟨21805, by decide⟩,⟨21806, by decide⟩,⟨21807, by decide⟩,⟨21808, by decide⟩,⟨21809, by decide⟩,⟨21810, by decide⟩,⟨21811, by decide⟩,⟨21812, by decide⟩,⟨21813, by decide⟩,⟨21814, by decide⟩,⟨21815, by decide⟩,⟨21816, by decide⟩]
def part5 : List (Fin 77381) := [⟨21817, by decide⟩,⟨21818, by decide⟩,⟨21819, by decide⟩,⟨21820, by decide⟩,⟨21821, by decide⟩,⟨21822, by decide⟩,⟨21823, by decide⟩,⟨21824, by decide⟩,⟨21825, by decide⟩,⟨21826, by decide⟩,⟨21827, by decide⟩,⟨21828, by decide⟩,⟨21829, by decide⟩,⟨21830, by decide⟩,⟨21831, by decide⟩,⟨21832, by decide⟩]
def part6 : List (Fin 77381) := [⟨21833, by decide⟩,⟨21834, by decide⟩,⟨21835, by decide⟩,⟨21836, by decide⟩,⟨21837, by decide⟩,⟨21838, by decide⟩,⟨21839, by decide⟩,⟨21840, by decide⟩,⟨21841, by decide⟩,⟨21842, by decide⟩,⟨21843, by decide⟩,⟨21844, by decide⟩,⟨21845, by decide⟩,⟨21846, by decide⟩,⟨21847, by decide⟩,⟨21848, by decide⟩]
def part7 : List (Fin 77381) := [⟨21849, by decide⟩,⟨21850, by decide⟩,⟨21851, by decide⟩,⟨21852, by decide⟩,⟨21853, by decide⟩,⟨21854, by decide⟩,⟨21855, by decide⟩,⟨21856, by decide⟩,⟨21857, by decide⟩,⟨21858, by decide⟩,⟨21859, by decide⟩,⟨21860, by decide⟩,⟨21861, by decide⟩,⟨21862, by decide⟩,⟨21863, by decide⟩,⟨21864, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21737 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21737 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_21737
