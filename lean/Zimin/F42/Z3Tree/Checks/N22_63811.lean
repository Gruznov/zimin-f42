import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63811`: IDs 63811 … 63938

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63811 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63811
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63811, by decide⟩,⟨63812, by decide⟩,⟨63813, by decide⟩,⟨63814, by decide⟩,⟨63815, by decide⟩,⟨63816, by decide⟩,⟨63817, by decide⟩,⟨63818, by decide⟩,⟨63819, by decide⟩,⟨63820, by decide⟩,⟨63821, by decide⟩,⟨63822, by decide⟩,⟨63823, by decide⟩,⟨63824, by decide⟩,⟨63825, by decide⟩,⟨63826, by decide⟩]
def part1 : List (Fin 77381) := [⟨63827, by decide⟩,⟨63828, by decide⟩,⟨63829, by decide⟩,⟨63830, by decide⟩,⟨63831, by decide⟩,⟨63832, by decide⟩,⟨63833, by decide⟩,⟨63834, by decide⟩,⟨63835, by decide⟩,⟨63836, by decide⟩,⟨63837, by decide⟩,⟨63838, by decide⟩,⟨63839, by decide⟩,⟨63840, by decide⟩,⟨63841, by decide⟩,⟨63842, by decide⟩]
def part2 : List (Fin 77381) := [⟨63843, by decide⟩,⟨63844, by decide⟩,⟨63845, by decide⟩,⟨63846, by decide⟩,⟨63847, by decide⟩,⟨63848, by decide⟩,⟨63849, by decide⟩,⟨63850, by decide⟩,⟨63851, by decide⟩,⟨63852, by decide⟩,⟨63853, by decide⟩,⟨63854, by decide⟩,⟨63855, by decide⟩,⟨63856, by decide⟩,⟨63857, by decide⟩,⟨63858, by decide⟩]
def part3 : List (Fin 77381) := [⟨63859, by decide⟩,⟨63860, by decide⟩,⟨63861, by decide⟩,⟨63862, by decide⟩,⟨63863, by decide⟩,⟨63864, by decide⟩,⟨63865, by decide⟩,⟨63866, by decide⟩,⟨63867, by decide⟩,⟨63868, by decide⟩,⟨63869, by decide⟩,⟨63870, by decide⟩,⟨63871, by decide⟩,⟨63872, by decide⟩,⟨63873, by decide⟩,⟨63874, by decide⟩]
def part4 : List (Fin 77381) := [⟨63875, by decide⟩,⟨63876, by decide⟩,⟨63877, by decide⟩,⟨63878, by decide⟩,⟨63879, by decide⟩,⟨63880, by decide⟩,⟨63881, by decide⟩,⟨63882, by decide⟩,⟨63883, by decide⟩,⟨63884, by decide⟩,⟨63885, by decide⟩,⟨63886, by decide⟩,⟨63887, by decide⟩,⟨63888, by decide⟩,⟨63889, by decide⟩,⟨63890, by decide⟩]
def part5 : List (Fin 77381) := [⟨63891, by decide⟩,⟨63892, by decide⟩,⟨63893, by decide⟩,⟨63894, by decide⟩,⟨63895, by decide⟩,⟨63896, by decide⟩,⟨63897, by decide⟩,⟨63898, by decide⟩,⟨63899, by decide⟩,⟨63900, by decide⟩,⟨63901, by decide⟩,⟨63902, by decide⟩,⟨63903, by decide⟩,⟨63904, by decide⟩,⟨63905, by decide⟩,⟨63906, by decide⟩]
def part6 : List (Fin 77381) := [⟨63907, by decide⟩,⟨63908, by decide⟩,⟨63909, by decide⟩,⟨63910, by decide⟩,⟨63911, by decide⟩,⟨63912, by decide⟩,⟨63913, by decide⟩,⟨63914, by decide⟩,⟨63915, by decide⟩,⟨63916, by decide⟩,⟨63917, by decide⟩,⟨63918, by decide⟩,⟨63919, by decide⟩,⟨63920, by decide⟩,⟨63921, by decide⟩,⟨63922, by decide⟩]
def part7 : List (Fin 77381) := [⟨63923, by decide⟩,⟨63924, by decide⟩,⟨63925, by decide⟩,⟨63926, by decide⟩,⟨63927, by decide⟩,⟨63928, by decide⟩,⟨63929, by decide⟩,⟨63930, by decide⟩,⟨63931, by decide⟩,⟨63932, by decide⟩,⟨63933, by decide⟩,⟨63934, by decide⟩,⟨63935, by decide⟩,⟨63936, by decide⟩,⟨63937, by decide⟩,⟨63938, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63811 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63811 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63811
