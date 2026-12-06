import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38819`: IDs 38819 … 38946

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38819 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38819
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38819, by decide⟩,⟨38820, by decide⟩,⟨38821, by decide⟩,⟨38822, by decide⟩,⟨38823, by decide⟩,⟨38824, by decide⟩,⟨38825, by decide⟩,⟨38826, by decide⟩,⟨38827, by decide⟩,⟨38828, by decide⟩,⟨38829, by decide⟩,⟨38830, by decide⟩,⟨38831, by decide⟩,⟨38832, by decide⟩,⟨38833, by decide⟩,⟨38834, by decide⟩]
def part1 : List (Fin 77381) := [⟨38835, by decide⟩,⟨38836, by decide⟩,⟨38837, by decide⟩,⟨38838, by decide⟩,⟨38839, by decide⟩,⟨38840, by decide⟩,⟨38841, by decide⟩,⟨38842, by decide⟩,⟨38843, by decide⟩,⟨38844, by decide⟩,⟨38845, by decide⟩,⟨38846, by decide⟩,⟨38847, by decide⟩,⟨38848, by decide⟩,⟨38849, by decide⟩,⟨38850, by decide⟩]
def part2 : List (Fin 77381) := [⟨38851, by decide⟩,⟨38852, by decide⟩,⟨38853, by decide⟩,⟨38854, by decide⟩,⟨38855, by decide⟩,⟨38856, by decide⟩,⟨38857, by decide⟩,⟨38858, by decide⟩,⟨38859, by decide⟩,⟨38860, by decide⟩,⟨38861, by decide⟩,⟨38862, by decide⟩,⟨38863, by decide⟩,⟨38864, by decide⟩,⟨38865, by decide⟩,⟨38866, by decide⟩]
def part3 : List (Fin 77381) := [⟨38867, by decide⟩,⟨38868, by decide⟩,⟨38869, by decide⟩,⟨38870, by decide⟩,⟨38871, by decide⟩,⟨38872, by decide⟩,⟨38873, by decide⟩,⟨38874, by decide⟩,⟨38875, by decide⟩,⟨38876, by decide⟩,⟨38877, by decide⟩,⟨38878, by decide⟩,⟨38879, by decide⟩,⟨38880, by decide⟩,⟨38881, by decide⟩,⟨38882, by decide⟩]
def part4 : List (Fin 77381) := [⟨38883, by decide⟩,⟨38884, by decide⟩,⟨38885, by decide⟩,⟨38886, by decide⟩,⟨38887, by decide⟩,⟨38888, by decide⟩,⟨38889, by decide⟩,⟨38890, by decide⟩,⟨38891, by decide⟩,⟨38892, by decide⟩,⟨38893, by decide⟩,⟨38894, by decide⟩,⟨38895, by decide⟩,⟨38896, by decide⟩,⟨38897, by decide⟩,⟨38898, by decide⟩]
def part5 : List (Fin 77381) := [⟨38899, by decide⟩,⟨38900, by decide⟩,⟨38901, by decide⟩,⟨38902, by decide⟩,⟨38903, by decide⟩,⟨38904, by decide⟩,⟨38905, by decide⟩,⟨38906, by decide⟩,⟨38907, by decide⟩,⟨38908, by decide⟩,⟨38909, by decide⟩,⟨38910, by decide⟩,⟨38911, by decide⟩,⟨38912, by decide⟩,⟨38913, by decide⟩,⟨38914, by decide⟩]
def part6 : List (Fin 77381) := [⟨38915, by decide⟩,⟨38916, by decide⟩,⟨38917, by decide⟩,⟨38918, by decide⟩,⟨38919, by decide⟩,⟨38920, by decide⟩,⟨38921, by decide⟩,⟨38922, by decide⟩,⟨38923, by decide⟩,⟨38924, by decide⟩,⟨38925, by decide⟩,⟨38926, by decide⟩,⟨38927, by decide⟩,⟨38928, by decide⟩,⟨38929, by decide⟩,⟨38930, by decide⟩]
def part7 : List (Fin 77381) := [⟨38931, by decide⟩,⟨38932, by decide⟩,⟨38933, by decide⟩,⟨38934, by decide⟩,⟨38935, by decide⟩,⟨38936, by decide⟩,⟨38937, by decide⟩,⟨38938, by decide⟩,⟨38939, by decide⟩,⟨38940, by decide⟩,⟨38941, by decide⟩,⟨38942, by decide⟩,⟨38943, by decide⟩,⟨38944, by decide⟩,⟨38945, by decide⟩,⟨38946, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38819 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38819 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38819
