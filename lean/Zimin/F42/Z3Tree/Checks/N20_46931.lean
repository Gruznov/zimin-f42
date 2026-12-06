import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_46931`: IDs 46931 … 47058

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46931 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_46931
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46931, by decide⟩,⟨46932, by decide⟩,⟨46933, by decide⟩,⟨46934, by decide⟩,⟨46935, by decide⟩,⟨46936, by decide⟩,⟨46937, by decide⟩,⟨46938, by decide⟩,⟨46939, by decide⟩,⟨46940, by decide⟩,⟨46941, by decide⟩,⟨46942, by decide⟩,⟨46943, by decide⟩,⟨46944, by decide⟩,⟨46945, by decide⟩,⟨46946, by decide⟩]
def part1 : List (Fin 77381) := [⟨46947, by decide⟩,⟨46948, by decide⟩,⟨46949, by decide⟩,⟨46950, by decide⟩,⟨46951, by decide⟩,⟨46952, by decide⟩,⟨46953, by decide⟩,⟨46954, by decide⟩,⟨46955, by decide⟩,⟨46956, by decide⟩,⟨46957, by decide⟩,⟨46958, by decide⟩,⟨46959, by decide⟩,⟨46960, by decide⟩,⟨46961, by decide⟩,⟨46962, by decide⟩]
def part2 : List (Fin 77381) := [⟨46963, by decide⟩,⟨46964, by decide⟩,⟨46965, by decide⟩,⟨46966, by decide⟩,⟨46967, by decide⟩,⟨46968, by decide⟩,⟨46969, by decide⟩,⟨46970, by decide⟩,⟨46971, by decide⟩,⟨46972, by decide⟩,⟨46973, by decide⟩,⟨46974, by decide⟩,⟨46975, by decide⟩,⟨46976, by decide⟩,⟨46977, by decide⟩,⟨46978, by decide⟩]
def part3 : List (Fin 77381) := [⟨46979, by decide⟩,⟨46980, by decide⟩,⟨46981, by decide⟩,⟨46982, by decide⟩,⟨46983, by decide⟩,⟨46984, by decide⟩,⟨46985, by decide⟩,⟨46986, by decide⟩,⟨46987, by decide⟩,⟨46988, by decide⟩,⟨46989, by decide⟩,⟨46990, by decide⟩,⟨46991, by decide⟩,⟨46992, by decide⟩,⟨46993, by decide⟩,⟨46994, by decide⟩]
def part4 : List (Fin 77381) := [⟨46995, by decide⟩,⟨46996, by decide⟩,⟨46997, by decide⟩,⟨46998, by decide⟩,⟨46999, by decide⟩,⟨47000, by decide⟩,⟨47001, by decide⟩,⟨47002, by decide⟩,⟨47003, by decide⟩,⟨47004, by decide⟩,⟨47005, by decide⟩,⟨47006, by decide⟩,⟨47007, by decide⟩,⟨47008, by decide⟩,⟨47009, by decide⟩,⟨47010, by decide⟩]
def part5 : List (Fin 77381) := [⟨47011, by decide⟩,⟨47012, by decide⟩,⟨47013, by decide⟩,⟨47014, by decide⟩,⟨47015, by decide⟩,⟨47016, by decide⟩,⟨47017, by decide⟩,⟨47018, by decide⟩,⟨47019, by decide⟩,⟨47020, by decide⟩,⟨47021, by decide⟩,⟨47022, by decide⟩,⟨47023, by decide⟩,⟨47024, by decide⟩,⟨47025, by decide⟩,⟨47026, by decide⟩]
def part6 : List (Fin 77381) := [⟨47027, by decide⟩,⟨47028, by decide⟩,⟨47029, by decide⟩,⟨47030, by decide⟩,⟨47031, by decide⟩,⟨47032, by decide⟩,⟨47033, by decide⟩,⟨47034, by decide⟩,⟨47035, by decide⟩,⟨47036, by decide⟩,⟨47037, by decide⟩,⟨47038, by decide⟩,⟨47039, by decide⟩,⟨47040, by decide⟩,⟨47041, by decide⟩,⟨47042, by decide⟩]
def part7 : List (Fin 77381) := [⟨47043, by decide⟩,⟨47044, by decide⟩,⟨47045, by decide⟩,⟨47046, by decide⟩,⟨47047, by decide⟩,⟨47048, by decide⟩,⟨47049, by decide⟩,⟨47050, by decide⟩,⟨47051, by decide⟩,⟨47052, by decide⟩,⟨47053, by decide⟩,⟨47054, by decide⟩,⟨47055, by decide⟩,⟨47056, by decide⟩,⟨47057, by decide⟩,⟨47058, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46931 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46931 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_46931
