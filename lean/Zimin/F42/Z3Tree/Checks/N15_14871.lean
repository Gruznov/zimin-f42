import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14871`: IDs 14871 … 14998

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14871 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14871
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14871, by decide⟩,⟨14872, by decide⟩,⟨14873, by decide⟩,⟨14874, by decide⟩,⟨14875, by decide⟩,⟨14876, by decide⟩,⟨14877, by decide⟩,⟨14878, by decide⟩,⟨14879, by decide⟩,⟨14880, by decide⟩,⟨14881, by decide⟩,⟨14882, by decide⟩,⟨14883, by decide⟩,⟨14884, by decide⟩,⟨14885, by decide⟩,⟨14886, by decide⟩]
def part1 : List (Fin 77381) := [⟨14887, by decide⟩,⟨14888, by decide⟩,⟨14889, by decide⟩,⟨14890, by decide⟩,⟨14891, by decide⟩,⟨14892, by decide⟩,⟨14893, by decide⟩,⟨14894, by decide⟩,⟨14895, by decide⟩,⟨14896, by decide⟩,⟨14897, by decide⟩,⟨14898, by decide⟩,⟨14899, by decide⟩,⟨14900, by decide⟩,⟨14901, by decide⟩,⟨14902, by decide⟩]
def part2 : List (Fin 77381) := [⟨14903, by decide⟩,⟨14904, by decide⟩,⟨14905, by decide⟩,⟨14906, by decide⟩,⟨14907, by decide⟩,⟨14908, by decide⟩,⟨14909, by decide⟩,⟨14910, by decide⟩,⟨14911, by decide⟩,⟨14912, by decide⟩,⟨14913, by decide⟩,⟨14914, by decide⟩,⟨14915, by decide⟩,⟨14916, by decide⟩,⟨14917, by decide⟩,⟨14918, by decide⟩]
def part3 : List (Fin 77381) := [⟨14919, by decide⟩,⟨14920, by decide⟩,⟨14921, by decide⟩,⟨14922, by decide⟩,⟨14923, by decide⟩,⟨14924, by decide⟩,⟨14925, by decide⟩,⟨14926, by decide⟩,⟨14927, by decide⟩,⟨14928, by decide⟩,⟨14929, by decide⟩,⟨14930, by decide⟩,⟨14931, by decide⟩,⟨14932, by decide⟩,⟨14933, by decide⟩,⟨14934, by decide⟩]
def part4 : List (Fin 77381) := [⟨14935, by decide⟩,⟨14936, by decide⟩,⟨14937, by decide⟩,⟨14938, by decide⟩,⟨14939, by decide⟩,⟨14940, by decide⟩,⟨14941, by decide⟩,⟨14942, by decide⟩,⟨14943, by decide⟩,⟨14944, by decide⟩,⟨14945, by decide⟩,⟨14946, by decide⟩,⟨14947, by decide⟩,⟨14948, by decide⟩,⟨14949, by decide⟩,⟨14950, by decide⟩]
def part5 : List (Fin 77381) := [⟨14951, by decide⟩,⟨14952, by decide⟩,⟨14953, by decide⟩,⟨14954, by decide⟩,⟨14955, by decide⟩,⟨14956, by decide⟩,⟨14957, by decide⟩,⟨14958, by decide⟩,⟨14959, by decide⟩,⟨14960, by decide⟩,⟨14961, by decide⟩,⟨14962, by decide⟩,⟨14963, by decide⟩,⟨14964, by decide⟩,⟨14965, by decide⟩,⟨14966, by decide⟩]
def part6 : List (Fin 77381) := [⟨14967, by decide⟩,⟨14968, by decide⟩,⟨14969, by decide⟩,⟨14970, by decide⟩,⟨14971, by decide⟩,⟨14972, by decide⟩,⟨14973, by decide⟩,⟨14974, by decide⟩,⟨14975, by decide⟩,⟨14976, by decide⟩,⟨14977, by decide⟩,⟨14978, by decide⟩,⟨14979, by decide⟩,⟨14980, by decide⟩,⟨14981, by decide⟩,⟨14982, by decide⟩]
def part7 : List (Fin 77381) := [⟨14983, by decide⟩,⟨14984, by decide⟩,⟨14985, by decide⟩,⟨14986, by decide⟩,⟨14987, by decide⟩,⟨14988, by decide⟩,⟨14989, by decide⟩,⟨14990, by decide⟩,⟨14991, by decide⟩,⟨14992, by decide⟩,⟨14993, by decide⟩,⟨14994, by decide⟩,⟨14995, by decide⟩,⟨14996, by decide⟩,⟨14997, by decide⟩,⟨14998, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14871 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14871 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14871
