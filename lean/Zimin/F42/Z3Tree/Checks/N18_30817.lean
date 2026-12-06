import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30817`: IDs 30817 … 30944

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30817 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30817
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30817, by decide⟩,⟨30818, by decide⟩,⟨30819, by decide⟩,⟨30820, by decide⟩,⟨30821, by decide⟩,⟨30822, by decide⟩,⟨30823, by decide⟩,⟨30824, by decide⟩,⟨30825, by decide⟩,⟨30826, by decide⟩,⟨30827, by decide⟩,⟨30828, by decide⟩,⟨30829, by decide⟩,⟨30830, by decide⟩,⟨30831, by decide⟩,⟨30832, by decide⟩]
def part1 : List (Fin 77381) := [⟨30833, by decide⟩,⟨30834, by decide⟩,⟨30835, by decide⟩,⟨30836, by decide⟩,⟨30837, by decide⟩,⟨30838, by decide⟩,⟨30839, by decide⟩,⟨30840, by decide⟩,⟨30841, by decide⟩,⟨30842, by decide⟩,⟨30843, by decide⟩,⟨30844, by decide⟩,⟨30845, by decide⟩,⟨30846, by decide⟩,⟨30847, by decide⟩,⟨30848, by decide⟩]
def part2 : List (Fin 77381) := [⟨30849, by decide⟩,⟨30850, by decide⟩,⟨30851, by decide⟩,⟨30852, by decide⟩,⟨30853, by decide⟩,⟨30854, by decide⟩,⟨30855, by decide⟩,⟨30856, by decide⟩,⟨30857, by decide⟩,⟨30858, by decide⟩,⟨30859, by decide⟩,⟨30860, by decide⟩,⟨30861, by decide⟩,⟨30862, by decide⟩,⟨30863, by decide⟩,⟨30864, by decide⟩]
def part3 : List (Fin 77381) := [⟨30865, by decide⟩,⟨30866, by decide⟩,⟨30867, by decide⟩,⟨30868, by decide⟩,⟨30869, by decide⟩,⟨30870, by decide⟩,⟨30871, by decide⟩,⟨30872, by decide⟩,⟨30873, by decide⟩,⟨30874, by decide⟩,⟨30875, by decide⟩,⟨30876, by decide⟩,⟨30877, by decide⟩,⟨30878, by decide⟩,⟨30879, by decide⟩,⟨30880, by decide⟩]
def part4 : List (Fin 77381) := [⟨30881, by decide⟩,⟨30882, by decide⟩,⟨30883, by decide⟩,⟨30884, by decide⟩,⟨30885, by decide⟩,⟨30886, by decide⟩,⟨30887, by decide⟩,⟨30888, by decide⟩,⟨30889, by decide⟩,⟨30890, by decide⟩,⟨30891, by decide⟩,⟨30892, by decide⟩,⟨30893, by decide⟩,⟨30894, by decide⟩,⟨30895, by decide⟩,⟨30896, by decide⟩]
def part5 : List (Fin 77381) := [⟨30897, by decide⟩,⟨30898, by decide⟩,⟨30899, by decide⟩,⟨30900, by decide⟩,⟨30901, by decide⟩,⟨30902, by decide⟩,⟨30903, by decide⟩,⟨30904, by decide⟩,⟨30905, by decide⟩,⟨30906, by decide⟩,⟨30907, by decide⟩,⟨30908, by decide⟩,⟨30909, by decide⟩,⟨30910, by decide⟩,⟨30911, by decide⟩,⟨30912, by decide⟩]
def part6 : List (Fin 77381) := [⟨30913, by decide⟩,⟨30914, by decide⟩,⟨30915, by decide⟩,⟨30916, by decide⟩,⟨30917, by decide⟩,⟨30918, by decide⟩,⟨30919, by decide⟩,⟨30920, by decide⟩,⟨30921, by decide⟩,⟨30922, by decide⟩,⟨30923, by decide⟩,⟨30924, by decide⟩,⟨30925, by decide⟩,⟨30926, by decide⟩,⟨30927, by decide⟩,⟨30928, by decide⟩]
def part7 : List (Fin 77381) := [⟨30929, by decide⟩,⟨30930, by decide⟩,⟨30931, by decide⟩,⟨30932, by decide⟩,⟨30933, by decide⟩,⟨30934, by decide⟩,⟨30935, by decide⟩,⟨30936, by decide⟩,⟨30937, by decide⟩,⟨30938, by decide⟩,⟨30939, by decide⟩,⟨30940, by decide⟩,⟨30941, by decide⟩,⟨30942, by decide⟩,⟨30943, by decide⟩,⟨30944, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30817 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30817 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30817
