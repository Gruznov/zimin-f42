import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_21003`: IDs 21003 … 21130

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21003 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_21003
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21003, by decide⟩,⟨21004, by decide⟩,⟨21005, by decide⟩,⟨21006, by decide⟩,⟨21007, by decide⟩,⟨21008, by decide⟩,⟨21009, by decide⟩,⟨21010, by decide⟩,⟨21011, by decide⟩,⟨21012, by decide⟩,⟨21013, by decide⟩,⟨21014, by decide⟩,⟨21015, by decide⟩,⟨21016, by decide⟩,⟨21017, by decide⟩,⟨21018, by decide⟩]
def part1 : List (Fin 77381) := [⟨21019, by decide⟩,⟨21020, by decide⟩,⟨21021, by decide⟩,⟨21022, by decide⟩,⟨21023, by decide⟩,⟨21024, by decide⟩,⟨21025, by decide⟩,⟨21026, by decide⟩,⟨21027, by decide⟩,⟨21028, by decide⟩,⟨21029, by decide⟩,⟨21030, by decide⟩,⟨21031, by decide⟩,⟨21032, by decide⟩,⟨21033, by decide⟩,⟨21034, by decide⟩]
def part2 : List (Fin 77381) := [⟨21035, by decide⟩,⟨21036, by decide⟩,⟨21037, by decide⟩,⟨21038, by decide⟩,⟨21039, by decide⟩,⟨21040, by decide⟩,⟨21041, by decide⟩,⟨21042, by decide⟩,⟨21043, by decide⟩,⟨21044, by decide⟩,⟨21045, by decide⟩,⟨21046, by decide⟩,⟨21047, by decide⟩,⟨21048, by decide⟩,⟨21049, by decide⟩,⟨21050, by decide⟩]
def part3 : List (Fin 77381) := [⟨21051, by decide⟩,⟨21052, by decide⟩,⟨21053, by decide⟩,⟨21054, by decide⟩,⟨21055, by decide⟩,⟨21056, by decide⟩,⟨21057, by decide⟩,⟨21058, by decide⟩,⟨21059, by decide⟩,⟨21060, by decide⟩,⟨21061, by decide⟩,⟨21062, by decide⟩,⟨21063, by decide⟩,⟨21064, by decide⟩,⟨21065, by decide⟩,⟨21066, by decide⟩]
def part4 : List (Fin 77381) := [⟨21067, by decide⟩,⟨21068, by decide⟩,⟨21069, by decide⟩,⟨21070, by decide⟩,⟨21071, by decide⟩,⟨21072, by decide⟩,⟨21073, by decide⟩,⟨21074, by decide⟩,⟨21075, by decide⟩,⟨21076, by decide⟩,⟨21077, by decide⟩,⟨21078, by decide⟩,⟨21079, by decide⟩,⟨21080, by decide⟩,⟨21081, by decide⟩,⟨21082, by decide⟩]
def part5 : List (Fin 77381) := [⟨21083, by decide⟩,⟨21084, by decide⟩,⟨21085, by decide⟩,⟨21086, by decide⟩,⟨21087, by decide⟩,⟨21088, by decide⟩,⟨21089, by decide⟩,⟨21090, by decide⟩,⟨21091, by decide⟩,⟨21092, by decide⟩,⟨21093, by decide⟩,⟨21094, by decide⟩,⟨21095, by decide⟩,⟨21096, by decide⟩,⟨21097, by decide⟩,⟨21098, by decide⟩]
def part6 : List (Fin 77381) := [⟨21099, by decide⟩,⟨21100, by decide⟩,⟨21101, by decide⟩,⟨21102, by decide⟩,⟨21103, by decide⟩,⟨21104, by decide⟩,⟨21105, by decide⟩,⟨21106, by decide⟩,⟨21107, by decide⟩,⟨21108, by decide⟩,⟨21109, by decide⟩,⟨21110, by decide⟩,⟨21111, by decide⟩,⟨21112, by decide⟩,⟨21113, by decide⟩,⟨21114, by decide⟩]
def part7 : List (Fin 77381) := [⟨21115, by decide⟩,⟨21116, by decide⟩,⟨21117, by decide⟩,⟨21118, by decide⟩,⟨21119, by decide⟩,⟨21120, by decide⟩,⟨21121, by decide⟩,⟨21122, by decide⟩,⟨21123, by decide⟩,⟨21124, by decide⟩,⟨21125, by decide⟩,⟨21126, by decide⟩,⟨21127, by decide⟩,⟨21128, by decide⟩,⟨21129, by decide⟩,⟨21130, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21003 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21003 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_21003
