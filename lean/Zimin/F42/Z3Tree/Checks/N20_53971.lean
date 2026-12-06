import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53971`: IDs 53971 … 54098

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53971 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53971
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53971, by decide⟩,⟨53972, by decide⟩,⟨53973, by decide⟩,⟨53974, by decide⟩,⟨53975, by decide⟩,⟨53976, by decide⟩,⟨53977, by decide⟩,⟨53978, by decide⟩,⟨53979, by decide⟩,⟨53980, by decide⟩,⟨53981, by decide⟩,⟨53982, by decide⟩,⟨53983, by decide⟩,⟨53984, by decide⟩,⟨53985, by decide⟩,⟨53986, by decide⟩]
def part1 : List (Fin 77381) := [⟨53987, by decide⟩,⟨53988, by decide⟩,⟨53989, by decide⟩,⟨53990, by decide⟩,⟨53991, by decide⟩,⟨53992, by decide⟩,⟨53993, by decide⟩,⟨53994, by decide⟩,⟨53995, by decide⟩,⟨53996, by decide⟩,⟨53997, by decide⟩,⟨53998, by decide⟩,⟨53999, by decide⟩,⟨54000, by decide⟩,⟨54001, by decide⟩,⟨54002, by decide⟩]
def part2 : List (Fin 77381) := [⟨54003, by decide⟩,⟨54004, by decide⟩,⟨54005, by decide⟩,⟨54006, by decide⟩,⟨54007, by decide⟩,⟨54008, by decide⟩,⟨54009, by decide⟩,⟨54010, by decide⟩,⟨54011, by decide⟩,⟨54012, by decide⟩,⟨54013, by decide⟩,⟨54014, by decide⟩,⟨54015, by decide⟩,⟨54016, by decide⟩,⟨54017, by decide⟩,⟨54018, by decide⟩]
def part3 : List (Fin 77381) := [⟨54019, by decide⟩,⟨54020, by decide⟩,⟨54021, by decide⟩,⟨54022, by decide⟩,⟨54023, by decide⟩,⟨54024, by decide⟩,⟨54025, by decide⟩,⟨54026, by decide⟩,⟨54027, by decide⟩,⟨54028, by decide⟩,⟨54029, by decide⟩,⟨54030, by decide⟩,⟨54031, by decide⟩,⟨54032, by decide⟩,⟨54033, by decide⟩,⟨54034, by decide⟩]
def part4 : List (Fin 77381) := [⟨54035, by decide⟩,⟨54036, by decide⟩,⟨54037, by decide⟩,⟨54038, by decide⟩,⟨54039, by decide⟩,⟨54040, by decide⟩,⟨54041, by decide⟩,⟨54042, by decide⟩,⟨54043, by decide⟩,⟨54044, by decide⟩,⟨54045, by decide⟩,⟨54046, by decide⟩,⟨54047, by decide⟩,⟨54048, by decide⟩,⟨54049, by decide⟩,⟨54050, by decide⟩]
def part5 : List (Fin 77381) := [⟨54051, by decide⟩,⟨54052, by decide⟩,⟨54053, by decide⟩,⟨54054, by decide⟩,⟨54055, by decide⟩,⟨54056, by decide⟩,⟨54057, by decide⟩,⟨54058, by decide⟩,⟨54059, by decide⟩,⟨54060, by decide⟩,⟨54061, by decide⟩,⟨54062, by decide⟩,⟨54063, by decide⟩,⟨54064, by decide⟩,⟨54065, by decide⟩,⟨54066, by decide⟩]
def part6 : List (Fin 77381) := [⟨54067, by decide⟩,⟨54068, by decide⟩,⟨54069, by decide⟩,⟨54070, by decide⟩,⟨54071, by decide⟩,⟨54072, by decide⟩,⟨54073, by decide⟩,⟨54074, by decide⟩,⟨54075, by decide⟩,⟨54076, by decide⟩,⟨54077, by decide⟩,⟨54078, by decide⟩,⟨54079, by decide⟩,⟨54080, by decide⟩,⟨54081, by decide⟩,⟨54082, by decide⟩]
def part7 : List (Fin 77381) := [⟨54083, by decide⟩,⟨54084, by decide⟩,⟨54085, by decide⟩,⟨54086, by decide⟩,⟨54087, by decide⟩,⟨54088, by decide⟩,⟨54089, by decide⟩,⟨54090, by decide⟩,⟨54091, by decide⟩,⟨54092, by decide⟩,⟨54093, by decide⟩,⟨54094, by decide⟩,⟨54095, by decide⟩,⟨54096, by decide⟩,⟨54097, by decide⟩,⟨54098, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53971 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53971 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53971
