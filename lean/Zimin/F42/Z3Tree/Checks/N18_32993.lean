import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32993`: IDs 32993 … 33120

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32993 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32993
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32993, by decide⟩,⟨32994, by decide⟩,⟨32995, by decide⟩,⟨32996, by decide⟩,⟨32997, by decide⟩,⟨32998, by decide⟩,⟨32999, by decide⟩,⟨33000, by decide⟩,⟨33001, by decide⟩,⟨33002, by decide⟩,⟨33003, by decide⟩,⟨33004, by decide⟩,⟨33005, by decide⟩,⟨33006, by decide⟩,⟨33007, by decide⟩,⟨33008, by decide⟩]
def part1 : List (Fin 77381) := [⟨33009, by decide⟩,⟨33010, by decide⟩,⟨33011, by decide⟩,⟨33012, by decide⟩,⟨33013, by decide⟩,⟨33014, by decide⟩,⟨33015, by decide⟩,⟨33016, by decide⟩,⟨33017, by decide⟩,⟨33018, by decide⟩,⟨33019, by decide⟩,⟨33020, by decide⟩,⟨33021, by decide⟩,⟨33022, by decide⟩,⟨33023, by decide⟩,⟨33024, by decide⟩]
def part2 : List (Fin 77381) := [⟨33025, by decide⟩,⟨33026, by decide⟩,⟨33027, by decide⟩,⟨33028, by decide⟩,⟨33029, by decide⟩,⟨33030, by decide⟩,⟨33031, by decide⟩,⟨33032, by decide⟩,⟨33033, by decide⟩,⟨33034, by decide⟩,⟨33035, by decide⟩,⟨33036, by decide⟩,⟨33037, by decide⟩,⟨33038, by decide⟩,⟨33039, by decide⟩,⟨33040, by decide⟩]
def part3 : List (Fin 77381) := [⟨33041, by decide⟩,⟨33042, by decide⟩,⟨33043, by decide⟩,⟨33044, by decide⟩,⟨33045, by decide⟩,⟨33046, by decide⟩,⟨33047, by decide⟩,⟨33048, by decide⟩,⟨33049, by decide⟩,⟨33050, by decide⟩,⟨33051, by decide⟩,⟨33052, by decide⟩,⟨33053, by decide⟩,⟨33054, by decide⟩,⟨33055, by decide⟩,⟨33056, by decide⟩]
def part4 : List (Fin 77381) := [⟨33057, by decide⟩,⟨33058, by decide⟩,⟨33059, by decide⟩,⟨33060, by decide⟩,⟨33061, by decide⟩,⟨33062, by decide⟩,⟨33063, by decide⟩,⟨33064, by decide⟩,⟨33065, by decide⟩,⟨33066, by decide⟩,⟨33067, by decide⟩,⟨33068, by decide⟩,⟨33069, by decide⟩,⟨33070, by decide⟩,⟨33071, by decide⟩,⟨33072, by decide⟩]
def part5 : List (Fin 77381) := [⟨33073, by decide⟩,⟨33074, by decide⟩,⟨33075, by decide⟩,⟨33076, by decide⟩,⟨33077, by decide⟩,⟨33078, by decide⟩,⟨33079, by decide⟩,⟨33080, by decide⟩,⟨33081, by decide⟩,⟨33082, by decide⟩,⟨33083, by decide⟩,⟨33084, by decide⟩,⟨33085, by decide⟩,⟨33086, by decide⟩,⟨33087, by decide⟩,⟨33088, by decide⟩]
def part6 : List (Fin 77381) := [⟨33089, by decide⟩,⟨33090, by decide⟩,⟨33091, by decide⟩,⟨33092, by decide⟩,⟨33093, by decide⟩,⟨33094, by decide⟩,⟨33095, by decide⟩,⟨33096, by decide⟩,⟨33097, by decide⟩,⟨33098, by decide⟩,⟨33099, by decide⟩,⟨33100, by decide⟩,⟨33101, by decide⟩,⟨33102, by decide⟩,⟨33103, by decide⟩,⟨33104, by decide⟩]
def part7 : List (Fin 77381) := [⟨33105, by decide⟩,⟨33106, by decide⟩,⟨33107, by decide⟩,⟨33108, by decide⟩,⟨33109, by decide⟩,⟨33110, by decide⟩,⟨33111, by decide⟩,⟨33112, by decide⟩,⟨33113, by decide⟩,⟨33114, by decide⟩,⟨33115, by decide⟩,⟨33116, by decide⟩,⟨33117, by decide⟩,⟨33118, by decide⟩,⟨33119, by decide⟩,⟨33120, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32993 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32993 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32993
