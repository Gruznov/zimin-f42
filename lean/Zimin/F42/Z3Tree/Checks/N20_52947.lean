import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52947`: IDs 52947 … 53074

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52947 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52947
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52947, by decide⟩,⟨52948, by decide⟩,⟨52949, by decide⟩,⟨52950, by decide⟩,⟨52951, by decide⟩,⟨52952, by decide⟩,⟨52953, by decide⟩,⟨52954, by decide⟩,⟨52955, by decide⟩,⟨52956, by decide⟩,⟨52957, by decide⟩,⟨52958, by decide⟩,⟨52959, by decide⟩,⟨52960, by decide⟩,⟨52961, by decide⟩,⟨52962, by decide⟩]
def part1 : List (Fin 77381) := [⟨52963, by decide⟩,⟨52964, by decide⟩,⟨52965, by decide⟩,⟨52966, by decide⟩,⟨52967, by decide⟩,⟨52968, by decide⟩,⟨52969, by decide⟩,⟨52970, by decide⟩,⟨52971, by decide⟩,⟨52972, by decide⟩,⟨52973, by decide⟩,⟨52974, by decide⟩,⟨52975, by decide⟩,⟨52976, by decide⟩,⟨52977, by decide⟩,⟨52978, by decide⟩]
def part2 : List (Fin 77381) := [⟨52979, by decide⟩,⟨52980, by decide⟩,⟨52981, by decide⟩,⟨52982, by decide⟩,⟨52983, by decide⟩,⟨52984, by decide⟩,⟨52985, by decide⟩,⟨52986, by decide⟩,⟨52987, by decide⟩,⟨52988, by decide⟩,⟨52989, by decide⟩,⟨52990, by decide⟩,⟨52991, by decide⟩,⟨52992, by decide⟩,⟨52993, by decide⟩,⟨52994, by decide⟩]
def part3 : List (Fin 77381) := [⟨52995, by decide⟩,⟨52996, by decide⟩,⟨52997, by decide⟩,⟨52998, by decide⟩,⟨52999, by decide⟩,⟨53000, by decide⟩,⟨53001, by decide⟩,⟨53002, by decide⟩,⟨53003, by decide⟩,⟨53004, by decide⟩,⟨53005, by decide⟩,⟨53006, by decide⟩,⟨53007, by decide⟩,⟨53008, by decide⟩,⟨53009, by decide⟩,⟨53010, by decide⟩]
def part4 : List (Fin 77381) := [⟨53011, by decide⟩,⟨53012, by decide⟩,⟨53013, by decide⟩,⟨53014, by decide⟩,⟨53015, by decide⟩,⟨53016, by decide⟩,⟨53017, by decide⟩,⟨53018, by decide⟩,⟨53019, by decide⟩,⟨53020, by decide⟩,⟨53021, by decide⟩,⟨53022, by decide⟩,⟨53023, by decide⟩,⟨53024, by decide⟩,⟨53025, by decide⟩,⟨53026, by decide⟩]
def part5 : List (Fin 77381) := [⟨53027, by decide⟩,⟨53028, by decide⟩,⟨53029, by decide⟩,⟨53030, by decide⟩,⟨53031, by decide⟩,⟨53032, by decide⟩,⟨53033, by decide⟩,⟨53034, by decide⟩,⟨53035, by decide⟩,⟨53036, by decide⟩,⟨53037, by decide⟩,⟨53038, by decide⟩,⟨53039, by decide⟩,⟨53040, by decide⟩,⟨53041, by decide⟩,⟨53042, by decide⟩]
def part6 : List (Fin 77381) := [⟨53043, by decide⟩,⟨53044, by decide⟩,⟨53045, by decide⟩,⟨53046, by decide⟩,⟨53047, by decide⟩,⟨53048, by decide⟩,⟨53049, by decide⟩,⟨53050, by decide⟩,⟨53051, by decide⟩,⟨53052, by decide⟩,⟨53053, by decide⟩,⟨53054, by decide⟩,⟨53055, by decide⟩,⟨53056, by decide⟩,⟨53057, by decide⟩,⟨53058, by decide⟩]
def part7 : List (Fin 77381) := [⟨53059, by decide⟩,⟨53060, by decide⟩,⟨53061, by decide⟩,⟨53062, by decide⟩,⟨53063, by decide⟩,⟨53064, by decide⟩,⟨53065, by decide⟩,⟨53066, by decide⟩,⟨53067, by decide⟩,⟨53068, by decide⟩,⟨53069, by decide⟩,⟨53070, by decide⟩,⟨53071, by decide⟩,⟨53072, by decide⟩,⟨53073, by decide⟩,⟨53074, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52947 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52947 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52947
