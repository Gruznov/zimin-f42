import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65859`: IDs 65859 … 65986

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65859 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65859
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65859, by decide⟩,⟨65860, by decide⟩,⟨65861, by decide⟩,⟨65862, by decide⟩,⟨65863, by decide⟩,⟨65864, by decide⟩,⟨65865, by decide⟩,⟨65866, by decide⟩,⟨65867, by decide⟩,⟨65868, by decide⟩,⟨65869, by decide⟩,⟨65870, by decide⟩,⟨65871, by decide⟩,⟨65872, by decide⟩,⟨65873, by decide⟩,⟨65874, by decide⟩]
def part1 : List (Fin 77381) := [⟨65875, by decide⟩,⟨65876, by decide⟩,⟨65877, by decide⟩,⟨65878, by decide⟩,⟨65879, by decide⟩,⟨65880, by decide⟩,⟨65881, by decide⟩,⟨65882, by decide⟩,⟨65883, by decide⟩,⟨65884, by decide⟩,⟨65885, by decide⟩,⟨65886, by decide⟩,⟨65887, by decide⟩,⟨65888, by decide⟩,⟨65889, by decide⟩,⟨65890, by decide⟩]
def part2 : List (Fin 77381) := [⟨65891, by decide⟩,⟨65892, by decide⟩,⟨65893, by decide⟩,⟨65894, by decide⟩,⟨65895, by decide⟩,⟨65896, by decide⟩,⟨65897, by decide⟩,⟨65898, by decide⟩,⟨65899, by decide⟩,⟨65900, by decide⟩,⟨65901, by decide⟩,⟨65902, by decide⟩,⟨65903, by decide⟩,⟨65904, by decide⟩,⟨65905, by decide⟩,⟨65906, by decide⟩]
def part3 : List (Fin 77381) := [⟨65907, by decide⟩,⟨65908, by decide⟩,⟨65909, by decide⟩,⟨65910, by decide⟩,⟨65911, by decide⟩,⟨65912, by decide⟩,⟨65913, by decide⟩,⟨65914, by decide⟩,⟨65915, by decide⟩,⟨65916, by decide⟩,⟨65917, by decide⟩,⟨65918, by decide⟩,⟨65919, by decide⟩,⟨65920, by decide⟩,⟨65921, by decide⟩,⟨65922, by decide⟩]
def part4 : List (Fin 77381) := [⟨65923, by decide⟩,⟨65924, by decide⟩,⟨65925, by decide⟩,⟨65926, by decide⟩,⟨65927, by decide⟩,⟨65928, by decide⟩,⟨65929, by decide⟩,⟨65930, by decide⟩,⟨65931, by decide⟩,⟨65932, by decide⟩,⟨65933, by decide⟩,⟨65934, by decide⟩,⟨65935, by decide⟩,⟨65936, by decide⟩,⟨65937, by decide⟩,⟨65938, by decide⟩]
def part5 : List (Fin 77381) := [⟨65939, by decide⟩,⟨65940, by decide⟩,⟨65941, by decide⟩,⟨65942, by decide⟩,⟨65943, by decide⟩,⟨65944, by decide⟩,⟨65945, by decide⟩,⟨65946, by decide⟩,⟨65947, by decide⟩,⟨65948, by decide⟩,⟨65949, by decide⟩,⟨65950, by decide⟩,⟨65951, by decide⟩,⟨65952, by decide⟩,⟨65953, by decide⟩,⟨65954, by decide⟩]
def part6 : List (Fin 77381) := [⟨65955, by decide⟩,⟨65956, by decide⟩,⟨65957, by decide⟩,⟨65958, by decide⟩,⟨65959, by decide⟩,⟨65960, by decide⟩,⟨65961, by decide⟩,⟨65962, by decide⟩,⟨65963, by decide⟩,⟨65964, by decide⟩,⟨65965, by decide⟩,⟨65966, by decide⟩,⟨65967, by decide⟩,⟨65968, by decide⟩,⟨65969, by decide⟩,⟨65970, by decide⟩]
def part7 : List (Fin 77381) := [⟨65971, by decide⟩,⟨65972, by decide⟩,⟨65973, by decide⟩,⟨65974, by decide⟩,⟨65975, by decide⟩,⟨65976, by decide⟩,⟨65977, by decide⟩,⟨65978, by decide⟩,⟨65979, by decide⟩,⟨65980, by decide⟩,⟨65981, by decide⟩,⟨65982, by decide⟩,⟨65983, by decide⟩,⟨65984, by decide⟩,⟨65985, by decide⟩,⟨65986, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65859 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65859 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65859
