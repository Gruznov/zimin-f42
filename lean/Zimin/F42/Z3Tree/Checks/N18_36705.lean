import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36705`: IDs 36705 … 36832

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36705 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36705
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36705, by decide⟩,⟨36706, by decide⟩,⟨36707, by decide⟩,⟨36708, by decide⟩,⟨36709, by decide⟩,⟨36710, by decide⟩,⟨36711, by decide⟩,⟨36712, by decide⟩,⟨36713, by decide⟩,⟨36714, by decide⟩,⟨36715, by decide⟩,⟨36716, by decide⟩,⟨36717, by decide⟩,⟨36718, by decide⟩,⟨36719, by decide⟩,⟨36720, by decide⟩]
def part1 : List (Fin 77381) := [⟨36721, by decide⟩,⟨36722, by decide⟩,⟨36723, by decide⟩,⟨36724, by decide⟩,⟨36725, by decide⟩,⟨36726, by decide⟩,⟨36727, by decide⟩,⟨36728, by decide⟩,⟨36729, by decide⟩,⟨36730, by decide⟩,⟨36731, by decide⟩,⟨36732, by decide⟩,⟨36733, by decide⟩,⟨36734, by decide⟩,⟨36735, by decide⟩,⟨36736, by decide⟩]
def part2 : List (Fin 77381) := [⟨36737, by decide⟩,⟨36738, by decide⟩,⟨36739, by decide⟩,⟨36740, by decide⟩,⟨36741, by decide⟩,⟨36742, by decide⟩,⟨36743, by decide⟩,⟨36744, by decide⟩,⟨36745, by decide⟩,⟨36746, by decide⟩,⟨36747, by decide⟩,⟨36748, by decide⟩,⟨36749, by decide⟩,⟨36750, by decide⟩,⟨36751, by decide⟩,⟨36752, by decide⟩]
def part3 : List (Fin 77381) := [⟨36753, by decide⟩,⟨36754, by decide⟩,⟨36755, by decide⟩,⟨36756, by decide⟩,⟨36757, by decide⟩,⟨36758, by decide⟩,⟨36759, by decide⟩,⟨36760, by decide⟩,⟨36761, by decide⟩,⟨36762, by decide⟩,⟨36763, by decide⟩,⟨36764, by decide⟩,⟨36765, by decide⟩,⟨36766, by decide⟩,⟨36767, by decide⟩,⟨36768, by decide⟩]
def part4 : List (Fin 77381) := [⟨36769, by decide⟩,⟨36770, by decide⟩,⟨36771, by decide⟩,⟨36772, by decide⟩,⟨36773, by decide⟩,⟨36774, by decide⟩,⟨36775, by decide⟩,⟨36776, by decide⟩,⟨36777, by decide⟩,⟨36778, by decide⟩,⟨36779, by decide⟩,⟨36780, by decide⟩,⟨36781, by decide⟩,⟨36782, by decide⟩,⟨36783, by decide⟩,⟨36784, by decide⟩]
def part5 : List (Fin 77381) := [⟨36785, by decide⟩,⟨36786, by decide⟩,⟨36787, by decide⟩,⟨36788, by decide⟩,⟨36789, by decide⟩,⟨36790, by decide⟩,⟨36791, by decide⟩,⟨36792, by decide⟩,⟨36793, by decide⟩,⟨36794, by decide⟩,⟨36795, by decide⟩,⟨36796, by decide⟩,⟨36797, by decide⟩,⟨36798, by decide⟩,⟨36799, by decide⟩,⟨36800, by decide⟩]
def part6 : List (Fin 77381) := [⟨36801, by decide⟩,⟨36802, by decide⟩,⟨36803, by decide⟩,⟨36804, by decide⟩,⟨36805, by decide⟩,⟨36806, by decide⟩,⟨36807, by decide⟩,⟨36808, by decide⟩,⟨36809, by decide⟩,⟨36810, by decide⟩,⟨36811, by decide⟩,⟨36812, by decide⟩,⟨36813, by decide⟩,⟨36814, by decide⟩,⟨36815, by decide⟩,⟨36816, by decide⟩]
def part7 : List (Fin 77381) := [⟨36817, by decide⟩,⟨36818, by decide⟩,⟨36819, by decide⟩,⟨36820, by decide⟩,⟨36821, by decide⟩,⟨36822, by decide⟩,⟨36823, by decide⟩,⟨36824, by decide⟩,⟨36825, by decide⟩,⟨36826, by decide⟩,⟨36827, by decide⟩,⟨36828, by decide⟩,⟨36829, by decide⟩,⟨36830, by decide⟩,⟨36831, by decide⟩,⟨36832, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36705 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36705 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36705
