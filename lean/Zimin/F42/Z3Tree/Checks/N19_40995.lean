import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40995`: IDs 40995 … 41122

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40995 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40995
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40995, by decide⟩,⟨40996, by decide⟩,⟨40997, by decide⟩,⟨40998, by decide⟩,⟨40999, by decide⟩,⟨41000, by decide⟩,⟨41001, by decide⟩,⟨41002, by decide⟩,⟨41003, by decide⟩,⟨41004, by decide⟩,⟨41005, by decide⟩,⟨41006, by decide⟩,⟨41007, by decide⟩,⟨41008, by decide⟩,⟨41009, by decide⟩,⟨41010, by decide⟩]
def part1 : List (Fin 77381) := [⟨41011, by decide⟩,⟨41012, by decide⟩,⟨41013, by decide⟩,⟨41014, by decide⟩,⟨41015, by decide⟩,⟨41016, by decide⟩,⟨41017, by decide⟩,⟨41018, by decide⟩,⟨41019, by decide⟩,⟨41020, by decide⟩,⟨41021, by decide⟩,⟨41022, by decide⟩,⟨41023, by decide⟩,⟨41024, by decide⟩,⟨41025, by decide⟩,⟨41026, by decide⟩]
def part2 : List (Fin 77381) := [⟨41027, by decide⟩,⟨41028, by decide⟩,⟨41029, by decide⟩,⟨41030, by decide⟩,⟨41031, by decide⟩,⟨41032, by decide⟩,⟨41033, by decide⟩,⟨41034, by decide⟩,⟨41035, by decide⟩,⟨41036, by decide⟩,⟨41037, by decide⟩,⟨41038, by decide⟩,⟨41039, by decide⟩,⟨41040, by decide⟩,⟨41041, by decide⟩,⟨41042, by decide⟩]
def part3 : List (Fin 77381) := [⟨41043, by decide⟩,⟨41044, by decide⟩,⟨41045, by decide⟩,⟨41046, by decide⟩,⟨41047, by decide⟩,⟨41048, by decide⟩,⟨41049, by decide⟩,⟨41050, by decide⟩,⟨41051, by decide⟩,⟨41052, by decide⟩,⟨41053, by decide⟩,⟨41054, by decide⟩,⟨41055, by decide⟩,⟨41056, by decide⟩,⟨41057, by decide⟩,⟨41058, by decide⟩]
def part4 : List (Fin 77381) := [⟨41059, by decide⟩,⟨41060, by decide⟩,⟨41061, by decide⟩,⟨41062, by decide⟩,⟨41063, by decide⟩,⟨41064, by decide⟩,⟨41065, by decide⟩,⟨41066, by decide⟩,⟨41067, by decide⟩,⟨41068, by decide⟩,⟨41069, by decide⟩,⟨41070, by decide⟩,⟨41071, by decide⟩,⟨41072, by decide⟩,⟨41073, by decide⟩,⟨41074, by decide⟩]
def part5 : List (Fin 77381) := [⟨41075, by decide⟩,⟨41076, by decide⟩,⟨41077, by decide⟩,⟨41078, by decide⟩,⟨41079, by decide⟩,⟨41080, by decide⟩,⟨41081, by decide⟩,⟨41082, by decide⟩,⟨41083, by decide⟩,⟨41084, by decide⟩,⟨41085, by decide⟩,⟨41086, by decide⟩,⟨41087, by decide⟩,⟨41088, by decide⟩,⟨41089, by decide⟩,⟨41090, by decide⟩]
def part6 : List (Fin 77381) := [⟨41091, by decide⟩,⟨41092, by decide⟩,⟨41093, by decide⟩,⟨41094, by decide⟩,⟨41095, by decide⟩,⟨41096, by decide⟩,⟨41097, by decide⟩,⟨41098, by decide⟩,⟨41099, by decide⟩,⟨41100, by decide⟩,⟨41101, by decide⟩,⟨41102, by decide⟩,⟨41103, by decide⟩,⟨41104, by decide⟩,⟨41105, by decide⟩,⟨41106, by decide⟩]
def part7 : List (Fin 77381) := [⟨41107, by decide⟩,⟨41108, by decide⟩,⟨41109, by decide⟩,⟨41110, by decide⟩,⟨41111, by decide⟩,⟨41112, by decide⟩,⟨41113, by decide⟩,⟨41114, by decide⟩,⟨41115, by decide⟩,⟨41116, by decide⟩,⟨41117, by decide⟩,⟨41118, by decide⟩,⟨41119, by decide⟩,⟨41120, by decide⟩,⟨41121, by decide⟩,⟨41122, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40995 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40995 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40995
