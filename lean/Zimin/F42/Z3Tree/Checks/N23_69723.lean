import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69723`: IDs 69723 … 69850

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69723 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69723
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69723, by decide⟩,⟨69724, by decide⟩,⟨69725, by decide⟩,⟨69726, by decide⟩,⟨69727, by decide⟩,⟨69728, by decide⟩,⟨69729, by decide⟩,⟨69730, by decide⟩,⟨69731, by decide⟩,⟨69732, by decide⟩,⟨69733, by decide⟩,⟨69734, by decide⟩,⟨69735, by decide⟩,⟨69736, by decide⟩,⟨69737, by decide⟩,⟨69738, by decide⟩]
def part1 : List (Fin 77381) := [⟨69739, by decide⟩,⟨69740, by decide⟩,⟨69741, by decide⟩,⟨69742, by decide⟩,⟨69743, by decide⟩,⟨69744, by decide⟩,⟨69745, by decide⟩,⟨69746, by decide⟩,⟨69747, by decide⟩,⟨69748, by decide⟩,⟨69749, by decide⟩,⟨69750, by decide⟩,⟨69751, by decide⟩,⟨69752, by decide⟩,⟨69753, by decide⟩,⟨69754, by decide⟩]
def part2 : List (Fin 77381) := [⟨69755, by decide⟩,⟨69756, by decide⟩,⟨69757, by decide⟩,⟨69758, by decide⟩,⟨69759, by decide⟩,⟨69760, by decide⟩,⟨69761, by decide⟩,⟨69762, by decide⟩,⟨69763, by decide⟩,⟨69764, by decide⟩,⟨69765, by decide⟩,⟨69766, by decide⟩,⟨69767, by decide⟩,⟨69768, by decide⟩,⟨69769, by decide⟩,⟨69770, by decide⟩]
def part3 : List (Fin 77381) := [⟨69771, by decide⟩,⟨69772, by decide⟩,⟨69773, by decide⟩,⟨69774, by decide⟩,⟨69775, by decide⟩,⟨69776, by decide⟩,⟨69777, by decide⟩,⟨69778, by decide⟩,⟨69779, by decide⟩,⟨69780, by decide⟩,⟨69781, by decide⟩,⟨69782, by decide⟩,⟨69783, by decide⟩,⟨69784, by decide⟩,⟨69785, by decide⟩,⟨69786, by decide⟩]
def part4 : List (Fin 77381) := [⟨69787, by decide⟩,⟨69788, by decide⟩,⟨69789, by decide⟩,⟨69790, by decide⟩,⟨69791, by decide⟩,⟨69792, by decide⟩,⟨69793, by decide⟩,⟨69794, by decide⟩,⟨69795, by decide⟩,⟨69796, by decide⟩,⟨69797, by decide⟩,⟨69798, by decide⟩,⟨69799, by decide⟩,⟨69800, by decide⟩,⟨69801, by decide⟩,⟨69802, by decide⟩]
def part5 : List (Fin 77381) := [⟨69803, by decide⟩,⟨69804, by decide⟩,⟨69805, by decide⟩,⟨69806, by decide⟩,⟨69807, by decide⟩,⟨69808, by decide⟩,⟨69809, by decide⟩,⟨69810, by decide⟩,⟨69811, by decide⟩,⟨69812, by decide⟩,⟨69813, by decide⟩,⟨69814, by decide⟩,⟨69815, by decide⟩,⟨69816, by decide⟩,⟨69817, by decide⟩,⟨69818, by decide⟩]
def part6 : List (Fin 77381) := [⟨69819, by decide⟩,⟨69820, by decide⟩,⟨69821, by decide⟩,⟨69822, by decide⟩,⟨69823, by decide⟩,⟨69824, by decide⟩,⟨69825, by decide⟩,⟨69826, by decide⟩,⟨69827, by decide⟩,⟨69828, by decide⟩,⟨69829, by decide⟩,⟨69830, by decide⟩,⟨69831, by decide⟩,⟨69832, by decide⟩,⟨69833, by decide⟩,⟨69834, by decide⟩]
def part7 : List (Fin 77381) := [⟨69835, by decide⟩,⟨69836, by decide⟩,⟨69837, by decide⟩,⟨69838, by decide⟩,⟨69839, by decide⟩,⟨69840, by decide⟩,⟨69841, by decide⟩,⟨69842, by decide⟩,⟨69843, by decide⟩,⟨69844, by decide⟩,⟨69845, by decide⟩,⟨69846, by decide⟩,⟨69847, by decide⟩,⟨69848, by decide⟩,⟨69849, by decide⟩,⟨69850, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69723 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69723 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69723
