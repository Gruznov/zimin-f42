import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34913`: IDs 34913 … 35040

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34913 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34913
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34913, by decide⟩,⟨34914, by decide⟩,⟨34915, by decide⟩,⟨34916, by decide⟩,⟨34917, by decide⟩,⟨34918, by decide⟩,⟨34919, by decide⟩,⟨34920, by decide⟩,⟨34921, by decide⟩,⟨34922, by decide⟩,⟨34923, by decide⟩,⟨34924, by decide⟩,⟨34925, by decide⟩,⟨34926, by decide⟩,⟨34927, by decide⟩,⟨34928, by decide⟩]
def part1 : List (Fin 77381) := [⟨34929, by decide⟩,⟨34930, by decide⟩,⟨34931, by decide⟩,⟨34932, by decide⟩,⟨34933, by decide⟩,⟨34934, by decide⟩,⟨34935, by decide⟩,⟨34936, by decide⟩,⟨34937, by decide⟩,⟨34938, by decide⟩,⟨34939, by decide⟩,⟨34940, by decide⟩,⟨34941, by decide⟩,⟨34942, by decide⟩,⟨34943, by decide⟩,⟨34944, by decide⟩]
def part2 : List (Fin 77381) := [⟨34945, by decide⟩,⟨34946, by decide⟩,⟨34947, by decide⟩,⟨34948, by decide⟩,⟨34949, by decide⟩,⟨34950, by decide⟩,⟨34951, by decide⟩,⟨34952, by decide⟩,⟨34953, by decide⟩,⟨34954, by decide⟩,⟨34955, by decide⟩,⟨34956, by decide⟩,⟨34957, by decide⟩,⟨34958, by decide⟩,⟨34959, by decide⟩,⟨34960, by decide⟩]
def part3 : List (Fin 77381) := [⟨34961, by decide⟩,⟨34962, by decide⟩,⟨34963, by decide⟩,⟨34964, by decide⟩,⟨34965, by decide⟩,⟨34966, by decide⟩,⟨34967, by decide⟩,⟨34968, by decide⟩,⟨34969, by decide⟩,⟨34970, by decide⟩,⟨34971, by decide⟩,⟨34972, by decide⟩,⟨34973, by decide⟩,⟨34974, by decide⟩,⟨34975, by decide⟩,⟨34976, by decide⟩]
def part4 : List (Fin 77381) := [⟨34977, by decide⟩,⟨34978, by decide⟩,⟨34979, by decide⟩,⟨34980, by decide⟩,⟨34981, by decide⟩,⟨34982, by decide⟩,⟨34983, by decide⟩,⟨34984, by decide⟩,⟨34985, by decide⟩,⟨34986, by decide⟩,⟨34987, by decide⟩,⟨34988, by decide⟩,⟨34989, by decide⟩,⟨34990, by decide⟩,⟨34991, by decide⟩,⟨34992, by decide⟩]
def part5 : List (Fin 77381) := [⟨34993, by decide⟩,⟨34994, by decide⟩,⟨34995, by decide⟩,⟨34996, by decide⟩,⟨34997, by decide⟩,⟨34998, by decide⟩,⟨34999, by decide⟩,⟨35000, by decide⟩,⟨35001, by decide⟩,⟨35002, by decide⟩,⟨35003, by decide⟩,⟨35004, by decide⟩,⟨35005, by decide⟩,⟨35006, by decide⟩,⟨35007, by decide⟩,⟨35008, by decide⟩]
def part6 : List (Fin 77381) := [⟨35009, by decide⟩,⟨35010, by decide⟩,⟨35011, by decide⟩,⟨35012, by decide⟩,⟨35013, by decide⟩,⟨35014, by decide⟩,⟨35015, by decide⟩,⟨35016, by decide⟩,⟨35017, by decide⟩,⟨35018, by decide⟩,⟨35019, by decide⟩,⟨35020, by decide⟩,⟨35021, by decide⟩,⟨35022, by decide⟩,⟨35023, by decide⟩,⟨35024, by decide⟩]
def part7 : List (Fin 77381) := [⟨35025, by decide⟩,⟨35026, by decide⟩,⟨35027, by decide⟩,⟨35028, by decide⟩,⟨35029, by decide⟩,⟨35030, by decide⟩,⟨35031, by decide⟩,⟨35032, by decide⟩,⟨35033, by decide⟩,⟨35034, by decide⟩,⟨35035, by decide⟩,⟨35036, by decide⟩,⟨35037, by decide⟩,⟨35038, by decide⟩,⟨35039, by decide⟩,⟨35040, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34913 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34913 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34913
