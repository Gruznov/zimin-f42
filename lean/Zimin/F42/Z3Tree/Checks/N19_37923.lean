import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_37923`: IDs 37923 … 38050

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37923 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_37923
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37923, by decide⟩,⟨37924, by decide⟩,⟨37925, by decide⟩,⟨37926, by decide⟩,⟨37927, by decide⟩,⟨37928, by decide⟩,⟨37929, by decide⟩,⟨37930, by decide⟩,⟨37931, by decide⟩,⟨37932, by decide⟩,⟨37933, by decide⟩,⟨37934, by decide⟩,⟨37935, by decide⟩,⟨37936, by decide⟩,⟨37937, by decide⟩,⟨37938, by decide⟩]
def part1 : List (Fin 77381) := [⟨37939, by decide⟩,⟨37940, by decide⟩,⟨37941, by decide⟩,⟨37942, by decide⟩,⟨37943, by decide⟩,⟨37944, by decide⟩,⟨37945, by decide⟩,⟨37946, by decide⟩,⟨37947, by decide⟩,⟨37948, by decide⟩,⟨37949, by decide⟩,⟨37950, by decide⟩,⟨37951, by decide⟩,⟨37952, by decide⟩,⟨37953, by decide⟩,⟨37954, by decide⟩]
def part2 : List (Fin 77381) := [⟨37955, by decide⟩,⟨37956, by decide⟩,⟨37957, by decide⟩,⟨37958, by decide⟩,⟨37959, by decide⟩,⟨37960, by decide⟩,⟨37961, by decide⟩,⟨37962, by decide⟩,⟨37963, by decide⟩,⟨37964, by decide⟩,⟨37965, by decide⟩,⟨37966, by decide⟩,⟨37967, by decide⟩,⟨37968, by decide⟩,⟨37969, by decide⟩,⟨37970, by decide⟩]
def part3 : List (Fin 77381) := [⟨37971, by decide⟩,⟨37972, by decide⟩,⟨37973, by decide⟩,⟨37974, by decide⟩,⟨37975, by decide⟩,⟨37976, by decide⟩,⟨37977, by decide⟩,⟨37978, by decide⟩,⟨37979, by decide⟩,⟨37980, by decide⟩,⟨37981, by decide⟩,⟨37982, by decide⟩,⟨37983, by decide⟩,⟨37984, by decide⟩,⟨37985, by decide⟩,⟨37986, by decide⟩]
def part4 : List (Fin 77381) := [⟨37987, by decide⟩,⟨37988, by decide⟩,⟨37989, by decide⟩,⟨37990, by decide⟩,⟨37991, by decide⟩,⟨37992, by decide⟩,⟨37993, by decide⟩,⟨37994, by decide⟩,⟨37995, by decide⟩,⟨37996, by decide⟩,⟨37997, by decide⟩,⟨37998, by decide⟩,⟨37999, by decide⟩,⟨38000, by decide⟩,⟨38001, by decide⟩,⟨38002, by decide⟩]
def part5 : List (Fin 77381) := [⟨38003, by decide⟩,⟨38004, by decide⟩,⟨38005, by decide⟩,⟨38006, by decide⟩,⟨38007, by decide⟩,⟨38008, by decide⟩,⟨38009, by decide⟩,⟨38010, by decide⟩,⟨38011, by decide⟩,⟨38012, by decide⟩,⟨38013, by decide⟩,⟨38014, by decide⟩,⟨38015, by decide⟩,⟨38016, by decide⟩,⟨38017, by decide⟩,⟨38018, by decide⟩]
def part6 : List (Fin 77381) := [⟨38019, by decide⟩,⟨38020, by decide⟩,⟨38021, by decide⟩,⟨38022, by decide⟩,⟨38023, by decide⟩,⟨38024, by decide⟩,⟨38025, by decide⟩,⟨38026, by decide⟩,⟨38027, by decide⟩,⟨38028, by decide⟩,⟨38029, by decide⟩,⟨38030, by decide⟩,⟨38031, by decide⟩,⟨38032, by decide⟩,⟨38033, by decide⟩,⟨38034, by decide⟩]
def part7 : List (Fin 77381) := [⟨38035, by decide⟩,⟨38036, by decide⟩,⟨38037, by decide⟩,⟨38038, by decide⟩,⟨38039, by decide⟩,⟨38040, by decide⟩,⟨38041, by decide⟩,⟨38042, by decide⟩,⟨38043, by decide⟩,⟨38044, by decide⟩,⟨38045, by decide⟩,⟨38046, by decide⟩,⟨38047, by decide⟩,⟨38048, by decide⟩,⟨38049, by decide⟩,⟨38050, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37923 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37923 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_37923
