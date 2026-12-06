import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59931`: IDs 59931 … 60058

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59931 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59931
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59931, by decide⟩,⟨59932, by decide⟩,⟨59933, by decide⟩,⟨59934, by decide⟩,⟨59935, by decide⟩,⟨59936, by decide⟩,⟨59937, by decide⟩,⟨59938, by decide⟩,⟨59939, by decide⟩,⟨59940, by decide⟩,⟨59941, by decide⟩,⟨59942, by decide⟩,⟨59943, by decide⟩,⟨59944, by decide⟩,⟨59945, by decide⟩,⟨59946, by decide⟩]
def part1 : List (Fin 77381) := [⟨59947, by decide⟩,⟨59948, by decide⟩,⟨59949, by decide⟩,⟨59950, by decide⟩,⟨59951, by decide⟩,⟨59952, by decide⟩,⟨59953, by decide⟩,⟨59954, by decide⟩,⟨59955, by decide⟩,⟨59956, by decide⟩,⟨59957, by decide⟩,⟨59958, by decide⟩,⟨59959, by decide⟩,⟨59960, by decide⟩,⟨59961, by decide⟩,⟨59962, by decide⟩]
def part2 : List (Fin 77381) := [⟨59963, by decide⟩,⟨59964, by decide⟩,⟨59965, by decide⟩,⟨59966, by decide⟩,⟨59967, by decide⟩,⟨59968, by decide⟩,⟨59969, by decide⟩,⟨59970, by decide⟩,⟨59971, by decide⟩,⟨59972, by decide⟩,⟨59973, by decide⟩,⟨59974, by decide⟩,⟨59975, by decide⟩,⟨59976, by decide⟩,⟨59977, by decide⟩,⟨59978, by decide⟩]
def part3 : List (Fin 77381) := [⟨59979, by decide⟩,⟨59980, by decide⟩,⟨59981, by decide⟩,⟨59982, by decide⟩,⟨59983, by decide⟩,⟨59984, by decide⟩,⟨59985, by decide⟩,⟨59986, by decide⟩,⟨59987, by decide⟩,⟨59988, by decide⟩,⟨59989, by decide⟩,⟨59990, by decide⟩,⟨59991, by decide⟩,⟨59992, by decide⟩,⟨59993, by decide⟩,⟨59994, by decide⟩]
def part4 : List (Fin 77381) := [⟨59995, by decide⟩,⟨59996, by decide⟩,⟨59997, by decide⟩,⟨59998, by decide⟩,⟨59999, by decide⟩,⟨60000, by decide⟩,⟨60001, by decide⟩,⟨60002, by decide⟩,⟨60003, by decide⟩,⟨60004, by decide⟩,⟨60005, by decide⟩,⟨60006, by decide⟩,⟨60007, by decide⟩,⟨60008, by decide⟩,⟨60009, by decide⟩,⟨60010, by decide⟩]
def part5 : List (Fin 77381) := [⟨60011, by decide⟩,⟨60012, by decide⟩,⟨60013, by decide⟩,⟨60014, by decide⟩,⟨60015, by decide⟩,⟨60016, by decide⟩,⟨60017, by decide⟩,⟨60018, by decide⟩,⟨60019, by decide⟩,⟨60020, by decide⟩,⟨60021, by decide⟩,⟨60022, by decide⟩,⟨60023, by decide⟩,⟨60024, by decide⟩,⟨60025, by decide⟩,⟨60026, by decide⟩]
def part6 : List (Fin 77381) := [⟨60027, by decide⟩,⟨60028, by decide⟩,⟨60029, by decide⟩,⟨60030, by decide⟩,⟨60031, by decide⟩,⟨60032, by decide⟩,⟨60033, by decide⟩,⟨60034, by decide⟩,⟨60035, by decide⟩,⟨60036, by decide⟩,⟨60037, by decide⟩,⟨60038, by decide⟩,⟨60039, by decide⟩,⟨60040, by decide⟩,⟨60041, by decide⟩,⟨60042, by decide⟩]
def part7 : List (Fin 77381) := [⟨60043, by decide⟩,⟨60044, by decide⟩,⟨60045, by decide⟩,⟨60046, by decide⟩,⟨60047, by decide⟩,⟨60048, by decide⟩,⟨60049, by decide⟩,⟨60050, by decide⟩,⟨60051, by decide⟩,⟨60052, by decide⟩,⟨60053, by decide⟩,⟨60054, by decide⟩,⟨60055, by decide⟩,⟨60056, by decide⟩,⟨60057, by decide⟩,⟨60058, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59931 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59931 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59931
