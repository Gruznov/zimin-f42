import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19979`: IDs 19979 … 20106

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19979 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19979
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19979, by decide⟩,⟨19980, by decide⟩,⟨19981, by decide⟩,⟨19982, by decide⟩,⟨19983, by decide⟩,⟨19984, by decide⟩,⟨19985, by decide⟩,⟨19986, by decide⟩,⟨19987, by decide⟩,⟨19988, by decide⟩,⟨19989, by decide⟩,⟨19990, by decide⟩,⟨19991, by decide⟩,⟨19992, by decide⟩,⟨19993, by decide⟩,⟨19994, by decide⟩]
def part1 : List (Fin 77381) := [⟨19995, by decide⟩,⟨19996, by decide⟩,⟨19997, by decide⟩,⟨19998, by decide⟩,⟨19999, by decide⟩,⟨20000, by decide⟩,⟨20001, by decide⟩,⟨20002, by decide⟩,⟨20003, by decide⟩,⟨20004, by decide⟩,⟨20005, by decide⟩,⟨20006, by decide⟩,⟨20007, by decide⟩,⟨20008, by decide⟩,⟨20009, by decide⟩,⟨20010, by decide⟩]
def part2 : List (Fin 77381) := [⟨20011, by decide⟩,⟨20012, by decide⟩,⟨20013, by decide⟩,⟨20014, by decide⟩,⟨20015, by decide⟩,⟨20016, by decide⟩,⟨20017, by decide⟩,⟨20018, by decide⟩,⟨20019, by decide⟩,⟨20020, by decide⟩,⟨20021, by decide⟩,⟨20022, by decide⟩,⟨20023, by decide⟩,⟨20024, by decide⟩,⟨20025, by decide⟩,⟨20026, by decide⟩]
def part3 : List (Fin 77381) := [⟨20027, by decide⟩,⟨20028, by decide⟩,⟨20029, by decide⟩,⟨20030, by decide⟩,⟨20031, by decide⟩,⟨20032, by decide⟩,⟨20033, by decide⟩,⟨20034, by decide⟩,⟨20035, by decide⟩,⟨20036, by decide⟩,⟨20037, by decide⟩,⟨20038, by decide⟩,⟨20039, by decide⟩,⟨20040, by decide⟩,⟨20041, by decide⟩,⟨20042, by decide⟩]
def part4 : List (Fin 77381) := [⟨20043, by decide⟩,⟨20044, by decide⟩,⟨20045, by decide⟩,⟨20046, by decide⟩,⟨20047, by decide⟩,⟨20048, by decide⟩,⟨20049, by decide⟩,⟨20050, by decide⟩,⟨20051, by decide⟩,⟨20052, by decide⟩,⟨20053, by decide⟩,⟨20054, by decide⟩,⟨20055, by decide⟩,⟨20056, by decide⟩,⟨20057, by decide⟩,⟨20058, by decide⟩]
def part5 : List (Fin 77381) := [⟨20059, by decide⟩,⟨20060, by decide⟩,⟨20061, by decide⟩,⟨20062, by decide⟩,⟨20063, by decide⟩,⟨20064, by decide⟩,⟨20065, by decide⟩,⟨20066, by decide⟩,⟨20067, by decide⟩,⟨20068, by decide⟩,⟨20069, by decide⟩,⟨20070, by decide⟩,⟨20071, by decide⟩,⟨20072, by decide⟩,⟨20073, by decide⟩,⟨20074, by decide⟩]
def part6 : List (Fin 77381) := [⟨20075, by decide⟩,⟨20076, by decide⟩,⟨20077, by decide⟩,⟨20078, by decide⟩,⟨20079, by decide⟩,⟨20080, by decide⟩,⟨20081, by decide⟩,⟨20082, by decide⟩,⟨20083, by decide⟩,⟨20084, by decide⟩,⟨20085, by decide⟩,⟨20086, by decide⟩,⟨20087, by decide⟩,⟨20088, by decide⟩,⟨20089, by decide⟩,⟨20090, by decide⟩]
def part7 : List (Fin 77381) := [⟨20091, by decide⟩,⟨20092, by decide⟩,⟨20093, by decide⟩,⟨20094, by decide⟩,⟨20095, by decide⟩,⟨20096, by decide⟩,⟨20097, by decide⟩,⟨20098, by decide⟩,⟨20099, by decide⟩,⟨20100, by decide⟩,⟨20101, by decide⟩,⟨20102, by decide⟩,⟨20103, by decide⟩,⟨20104, by decide⟩,⟨20105, by decide⟩,⟨20106, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19979 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19979 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19979
