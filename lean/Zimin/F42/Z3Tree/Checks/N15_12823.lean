import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12823`: IDs 12823 … 12950

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12823 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12823
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12823, by decide⟩,⟨12824, by decide⟩,⟨12825, by decide⟩,⟨12826, by decide⟩,⟨12827, by decide⟩,⟨12828, by decide⟩,⟨12829, by decide⟩,⟨12830, by decide⟩,⟨12831, by decide⟩,⟨12832, by decide⟩,⟨12833, by decide⟩,⟨12834, by decide⟩,⟨12835, by decide⟩,⟨12836, by decide⟩,⟨12837, by decide⟩,⟨12838, by decide⟩]
def part1 : List (Fin 77381) := [⟨12839, by decide⟩,⟨12840, by decide⟩,⟨12841, by decide⟩,⟨12842, by decide⟩,⟨12843, by decide⟩,⟨12844, by decide⟩,⟨12845, by decide⟩,⟨12846, by decide⟩,⟨12847, by decide⟩,⟨12848, by decide⟩,⟨12849, by decide⟩,⟨12850, by decide⟩,⟨12851, by decide⟩,⟨12852, by decide⟩,⟨12853, by decide⟩,⟨12854, by decide⟩]
def part2 : List (Fin 77381) := [⟨12855, by decide⟩,⟨12856, by decide⟩,⟨12857, by decide⟩,⟨12858, by decide⟩,⟨12859, by decide⟩,⟨12860, by decide⟩,⟨12861, by decide⟩,⟨12862, by decide⟩,⟨12863, by decide⟩,⟨12864, by decide⟩,⟨12865, by decide⟩,⟨12866, by decide⟩,⟨12867, by decide⟩,⟨12868, by decide⟩,⟨12869, by decide⟩,⟨12870, by decide⟩]
def part3 : List (Fin 77381) := [⟨12871, by decide⟩,⟨12872, by decide⟩,⟨12873, by decide⟩,⟨12874, by decide⟩,⟨12875, by decide⟩,⟨12876, by decide⟩,⟨12877, by decide⟩,⟨12878, by decide⟩,⟨12879, by decide⟩,⟨12880, by decide⟩,⟨12881, by decide⟩,⟨12882, by decide⟩,⟨12883, by decide⟩,⟨12884, by decide⟩,⟨12885, by decide⟩,⟨12886, by decide⟩]
def part4 : List (Fin 77381) := [⟨12887, by decide⟩,⟨12888, by decide⟩,⟨12889, by decide⟩,⟨12890, by decide⟩,⟨12891, by decide⟩,⟨12892, by decide⟩,⟨12893, by decide⟩,⟨12894, by decide⟩,⟨12895, by decide⟩,⟨12896, by decide⟩,⟨12897, by decide⟩,⟨12898, by decide⟩,⟨12899, by decide⟩,⟨12900, by decide⟩,⟨12901, by decide⟩,⟨12902, by decide⟩]
def part5 : List (Fin 77381) := [⟨12903, by decide⟩,⟨12904, by decide⟩,⟨12905, by decide⟩,⟨12906, by decide⟩,⟨12907, by decide⟩,⟨12908, by decide⟩,⟨12909, by decide⟩,⟨12910, by decide⟩,⟨12911, by decide⟩,⟨12912, by decide⟩,⟨12913, by decide⟩,⟨12914, by decide⟩,⟨12915, by decide⟩,⟨12916, by decide⟩,⟨12917, by decide⟩,⟨12918, by decide⟩]
def part6 : List (Fin 77381) := [⟨12919, by decide⟩,⟨12920, by decide⟩,⟨12921, by decide⟩,⟨12922, by decide⟩,⟨12923, by decide⟩,⟨12924, by decide⟩,⟨12925, by decide⟩,⟨12926, by decide⟩,⟨12927, by decide⟩,⟨12928, by decide⟩,⟨12929, by decide⟩,⟨12930, by decide⟩,⟨12931, by decide⟩,⟨12932, by decide⟩,⟨12933, by decide⟩,⟨12934, by decide⟩]
def part7 : List (Fin 77381) := [⟨12935, by decide⟩,⟨12936, by decide⟩,⟨12937, by decide⟩,⟨12938, by decide⟩,⟨12939, by decide⟩,⟨12940, by decide⟩,⟨12941, by decide⟩,⟨12942, by decide⟩,⟨12943, by decide⟩,⟨12944, by decide⟩,⟨12945, by decide⟩,⟨12946, by decide⟩,⟨12947, by decide⟩,⟨12948, by decide⟩,⟨12949, by decide⟩,⟨12950, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12823 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12823 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12823
