import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48851`: IDs 48851 … 48978

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48851 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48851
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48851, by decide⟩,⟨48852, by decide⟩,⟨48853, by decide⟩,⟨48854, by decide⟩,⟨48855, by decide⟩,⟨48856, by decide⟩,⟨48857, by decide⟩,⟨48858, by decide⟩,⟨48859, by decide⟩,⟨48860, by decide⟩,⟨48861, by decide⟩,⟨48862, by decide⟩,⟨48863, by decide⟩,⟨48864, by decide⟩,⟨48865, by decide⟩,⟨48866, by decide⟩]
def part1 : List (Fin 77381) := [⟨48867, by decide⟩,⟨48868, by decide⟩,⟨48869, by decide⟩,⟨48870, by decide⟩,⟨48871, by decide⟩,⟨48872, by decide⟩,⟨48873, by decide⟩,⟨48874, by decide⟩,⟨48875, by decide⟩,⟨48876, by decide⟩,⟨48877, by decide⟩,⟨48878, by decide⟩,⟨48879, by decide⟩,⟨48880, by decide⟩,⟨48881, by decide⟩,⟨48882, by decide⟩]
def part2 : List (Fin 77381) := [⟨48883, by decide⟩,⟨48884, by decide⟩,⟨48885, by decide⟩,⟨48886, by decide⟩,⟨48887, by decide⟩,⟨48888, by decide⟩,⟨48889, by decide⟩,⟨48890, by decide⟩,⟨48891, by decide⟩,⟨48892, by decide⟩,⟨48893, by decide⟩,⟨48894, by decide⟩,⟨48895, by decide⟩,⟨48896, by decide⟩,⟨48897, by decide⟩,⟨48898, by decide⟩]
def part3 : List (Fin 77381) := [⟨48899, by decide⟩,⟨48900, by decide⟩,⟨48901, by decide⟩,⟨48902, by decide⟩,⟨48903, by decide⟩,⟨48904, by decide⟩,⟨48905, by decide⟩,⟨48906, by decide⟩,⟨48907, by decide⟩,⟨48908, by decide⟩,⟨48909, by decide⟩,⟨48910, by decide⟩,⟨48911, by decide⟩,⟨48912, by decide⟩,⟨48913, by decide⟩,⟨48914, by decide⟩]
def part4 : List (Fin 77381) := [⟨48915, by decide⟩,⟨48916, by decide⟩,⟨48917, by decide⟩,⟨48918, by decide⟩,⟨48919, by decide⟩,⟨48920, by decide⟩,⟨48921, by decide⟩,⟨48922, by decide⟩,⟨48923, by decide⟩,⟨48924, by decide⟩,⟨48925, by decide⟩,⟨48926, by decide⟩,⟨48927, by decide⟩,⟨48928, by decide⟩,⟨48929, by decide⟩,⟨48930, by decide⟩]
def part5 : List (Fin 77381) := [⟨48931, by decide⟩,⟨48932, by decide⟩,⟨48933, by decide⟩,⟨48934, by decide⟩,⟨48935, by decide⟩,⟨48936, by decide⟩,⟨48937, by decide⟩,⟨48938, by decide⟩,⟨48939, by decide⟩,⟨48940, by decide⟩,⟨48941, by decide⟩,⟨48942, by decide⟩,⟨48943, by decide⟩,⟨48944, by decide⟩,⟨48945, by decide⟩,⟨48946, by decide⟩]
def part6 : List (Fin 77381) := [⟨48947, by decide⟩,⟨48948, by decide⟩,⟨48949, by decide⟩,⟨48950, by decide⟩,⟨48951, by decide⟩,⟨48952, by decide⟩,⟨48953, by decide⟩,⟨48954, by decide⟩,⟨48955, by decide⟩,⟨48956, by decide⟩,⟨48957, by decide⟩,⟨48958, by decide⟩,⟨48959, by decide⟩,⟨48960, by decide⟩,⟨48961, by decide⟩,⟨48962, by decide⟩]
def part7 : List (Fin 77381) := [⟨48963, by decide⟩,⟨48964, by decide⟩,⟨48965, by decide⟩,⟨48966, by decide⟩,⟨48967, by decide⟩,⟨48968, by decide⟩,⟨48969, by decide⟩,⟨48970, by decide⟩,⟨48971, by decide⟩,⟨48972, by decide⟩,⟨48973, by decide⟩,⟨48974, by decide⟩,⟨48975, by decide⟩,⟨48976, by decide⟩,⟨48977, by decide⟩,⟨48978, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48851 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48851 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48851
