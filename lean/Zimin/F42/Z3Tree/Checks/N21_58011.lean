import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58011`: IDs 58011 … 58138

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58011 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58011
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58011, by decide⟩,⟨58012, by decide⟩,⟨58013, by decide⟩,⟨58014, by decide⟩,⟨58015, by decide⟩,⟨58016, by decide⟩,⟨58017, by decide⟩,⟨58018, by decide⟩,⟨58019, by decide⟩,⟨58020, by decide⟩,⟨58021, by decide⟩,⟨58022, by decide⟩,⟨58023, by decide⟩,⟨58024, by decide⟩,⟨58025, by decide⟩,⟨58026, by decide⟩]
def part1 : List (Fin 77381) := [⟨58027, by decide⟩,⟨58028, by decide⟩,⟨58029, by decide⟩,⟨58030, by decide⟩,⟨58031, by decide⟩,⟨58032, by decide⟩,⟨58033, by decide⟩,⟨58034, by decide⟩,⟨58035, by decide⟩,⟨58036, by decide⟩,⟨58037, by decide⟩,⟨58038, by decide⟩,⟨58039, by decide⟩,⟨58040, by decide⟩,⟨58041, by decide⟩,⟨58042, by decide⟩]
def part2 : List (Fin 77381) := [⟨58043, by decide⟩,⟨58044, by decide⟩,⟨58045, by decide⟩,⟨58046, by decide⟩,⟨58047, by decide⟩,⟨58048, by decide⟩,⟨58049, by decide⟩,⟨58050, by decide⟩,⟨58051, by decide⟩,⟨58052, by decide⟩,⟨58053, by decide⟩,⟨58054, by decide⟩,⟨58055, by decide⟩,⟨58056, by decide⟩,⟨58057, by decide⟩,⟨58058, by decide⟩]
def part3 : List (Fin 77381) := [⟨58059, by decide⟩,⟨58060, by decide⟩,⟨58061, by decide⟩,⟨58062, by decide⟩,⟨58063, by decide⟩,⟨58064, by decide⟩,⟨58065, by decide⟩,⟨58066, by decide⟩,⟨58067, by decide⟩,⟨58068, by decide⟩,⟨58069, by decide⟩,⟨58070, by decide⟩,⟨58071, by decide⟩,⟨58072, by decide⟩,⟨58073, by decide⟩,⟨58074, by decide⟩]
def part4 : List (Fin 77381) := [⟨58075, by decide⟩,⟨58076, by decide⟩,⟨58077, by decide⟩,⟨58078, by decide⟩,⟨58079, by decide⟩,⟨58080, by decide⟩,⟨58081, by decide⟩,⟨58082, by decide⟩,⟨58083, by decide⟩,⟨58084, by decide⟩,⟨58085, by decide⟩,⟨58086, by decide⟩,⟨58087, by decide⟩,⟨58088, by decide⟩,⟨58089, by decide⟩,⟨58090, by decide⟩]
def part5 : List (Fin 77381) := [⟨58091, by decide⟩,⟨58092, by decide⟩,⟨58093, by decide⟩,⟨58094, by decide⟩,⟨58095, by decide⟩,⟨58096, by decide⟩,⟨58097, by decide⟩,⟨58098, by decide⟩,⟨58099, by decide⟩,⟨58100, by decide⟩,⟨58101, by decide⟩,⟨58102, by decide⟩,⟨58103, by decide⟩,⟨58104, by decide⟩,⟨58105, by decide⟩,⟨58106, by decide⟩]
def part6 : List (Fin 77381) := [⟨58107, by decide⟩,⟨58108, by decide⟩,⟨58109, by decide⟩,⟨58110, by decide⟩,⟨58111, by decide⟩,⟨58112, by decide⟩,⟨58113, by decide⟩,⟨58114, by decide⟩,⟨58115, by decide⟩,⟨58116, by decide⟩,⟨58117, by decide⟩,⟨58118, by decide⟩,⟨58119, by decide⟩,⟨58120, by decide⟩,⟨58121, by decide⟩,⟨58122, by decide⟩]
def part7 : List (Fin 77381) := [⟨58123, by decide⟩,⟨58124, by decide⟩,⟨58125, by decide⟩,⟨58126, by decide⟩,⟨58127, by decide⟩,⟨58128, by decide⟩,⟨58129, by decide⟩,⟨58130, by decide⟩,⟨58131, by decide⟩,⟨58132, by decide⟩,⟨58133, by decide⟩,⟨58134, by decide⟩,⟨58135, by decide⟩,⟨58136, by decide⟩,⟨58137, by decide⟩,⟨58138, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58011 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58011 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58011
