import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73799`: IDs 73799 … 73926

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73799 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73799
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73799, by decide⟩,⟨73800, by decide⟩,⟨73801, by decide⟩,⟨73802, by decide⟩,⟨73803, by decide⟩,⟨73804, by decide⟩,⟨73805, by decide⟩,⟨73806, by decide⟩,⟨73807, by decide⟩,⟨73808, by decide⟩,⟨73809, by decide⟩,⟨73810, by decide⟩,⟨73811, by decide⟩,⟨73812, by decide⟩,⟨73813, by decide⟩,⟨73814, by decide⟩]
def part1 : List (Fin 77381) := [⟨73815, by decide⟩,⟨73816, by decide⟩,⟨73817, by decide⟩,⟨73818, by decide⟩,⟨73819, by decide⟩,⟨73820, by decide⟩,⟨73821, by decide⟩,⟨73822, by decide⟩,⟨73823, by decide⟩,⟨73824, by decide⟩,⟨73825, by decide⟩,⟨73826, by decide⟩,⟨73827, by decide⟩,⟨73828, by decide⟩,⟨73829, by decide⟩,⟨73830, by decide⟩]
def part2 : List (Fin 77381) := [⟨73831, by decide⟩,⟨73832, by decide⟩,⟨73833, by decide⟩,⟨73834, by decide⟩,⟨73835, by decide⟩,⟨73836, by decide⟩,⟨73837, by decide⟩,⟨73838, by decide⟩,⟨73839, by decide⟩,⟨73840, by decide⟩,⟨73841, by decide⟩,⟨73842, by decide⟩,⟨73843, by decide⟩,⟨73844, by decide⟩,⟨73845, by decide⟩,⟨73846, by decide⟩]
def part3 : List (Fin 77381) := [⟨73847, by decide⟩,⟨73848, by decide⟩,⟨73849, by decide⟩,⟨73850, by decide⟩,⟨73851, by decide⟩,⟨73852, by decide⟩,⟨73853, by decide⟩,⟨73854, by decide⟩,⟨73855, by decide⟩,⟨73856, by decide⟩,⟨73857, by decide⟩,⟨73858, by decide⟩,⟨73859, by decide⟩,⟨73860, by decide⟩,⟨73861, by decide⟩,⟨73862, by decide⟩]
def part4 : List (Fin 77381) := [⟨73863, by decide⟩,⟨73864, by decide⟩,⟨73865, by decide⟩,⟨73866, by decide⟩,⟨73867, by decide⟩,⟨73868, by decide⟩,⟨73869, by decide⟩,⟨73870, by decide⟩,⟨73871, by decide⟩,⟨73872, by decide⟩,⟨73873, by decide⟩,⟨73874, by decide⟩,⟨73875, by decide⟩,⟨73876, by decide⟩,⟨73877, by decide⟩,⟨73878, by decide⟩]
def part5 : List (Fin 77381) := [⟨73879, by decide⟩,⟨73880, by decide⟩,⟨73881, by decide⟩,⟨73882, by decide⟩,⟨73883, by decide⟩,⟨73884, by decide⟩,⟨73885, by decide⟩,⟨73886, by decide⟩,⟨73887, by decide⟩,⟨73888, by decide⟩,⟨73889, by decide⟩,⟨73890, by decide⟩,⟨73891, by decide⟩,⟨73892, by decide⟩,⟨73893, by decide⟩,⟨73894, by decide⟩]
def part6 : List (Fin 77381) := [⟨73895, by decide⟩,⟨73896, by decide⟩,⟨73897, by decide⟩,⟨73898, by decide⟩,⟨73899, by decide⟩,⟨73900, by decide⟩,⟨73901, by decide⟩,⟨73902, by decide⟩,⟨73903, by decide⟩,⟨73904, by decide⟩,⟨73905, by decide⟩,⟨73906, by decide⟩,⟨73907, by decide⟩,⟨73908, by decide⟩,⟨73909, by decide⟩,⟨73910, by decide⟩]
def part7 : List (Fin 77381) := [⟨73911, by decide⟩,⟨73912, by decide⟩,⟨73913, by decide⟩,⟨73914, by decide⟩,⟨73915, by decide⟩,⟨73916, by decide⟩,⟨73917, by decide⟩,⟨73918, by decide⟩,⟨73919, by decide⟩,⟨73920, by decide⟩,⟨73921, by decide⟩,⟨73922, by decide⟩,⟨73923, by decide⟩,⟨73924, by decide⟩,⟨73925, by decide⟩,⟨73926, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73799 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73799 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73799
