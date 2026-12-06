import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_72027`: IDs 72027 … 72154

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72027 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_72027
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72027, by decide⟩,⟨72028, by decide⟩,⟨72029, by decide⟩,⟨72030, by decide⟩,⟨72031, by decide⟩,⟨72032, by decide⟩,⟨72033, by decide⟩,⟨72034, by decide⟩,⟨72035, by decide⟩,⟨72036, by decide⟩,⟨72037, by decide⟩,⟨72038, by decide⟩,⟨72039, by decide⟩,⟨72040, by decide⟩,⟨72041, by decide⟩,⟨72042, by decide⟩]
def part1 : List (Fin 77381) := [⟨72043, by decide⟩,⟨72044, by decide⟩,⟨72045, by decide⟩,⟨72046, by decide⟩,⟨72047, by decide⟩,⟨72048, by decide⟩,⟨72049, by decide⟩,⟨72050, by decide⟩,⟨72051, by decide⟩,⟨72052, by decide⟩,⟨72053, by decide⟩,⟨72054, by decide⟩,⟨72055, by decide⟩,⟨72056, by decide⟩,⟨72057, by decide⟩,⟨72058, by decide⟩]
def part2 : List (Fin 77381) := [⟨72059, by decide⟩,⟨72060, by decide⟩,⟨72061, by decide⟩,⟨72062, by decide⟩,⟨72063, by decide⟩,⟨72064, by decide⟩,⟨72065, by decide⟩,⟨72066, by decide⟩,⟨72067, by decide⟩,⟨72068, by decide⟩,⟨72069, by decide⟩,⟨72070, by decide⟩,⟨72071, by decide⟩,⟨72072, by decide⟩,⟨72073, by decide⟩,⟨72074, by decide⟩]
def part3 : List (Fin 77381) := [⟨72075, by decide⟩,⟨72076, by decide⟩,⟨72077, by decide⟩,⟨72078, by decide⟩,⟨72079, by decide⟩,⟨72080, by decide⟩,⟨72081, by decide⟩,⟨72082, by decide⟩,⟨72083, by decide⟩,⟨72084, by decide⟩,⟨72085, by decide⟩,⟨72086, by decide⟩,⟨72087, by decide⟩,⟨72088, by decide⟩,⟨72089, by decide⟩,⟨72090, by decide⟩]
def part4 : List (Fin 77381) := [⟨72091, by decide⟩,⟨72092, by decide⟩,⟨72093, by decide⟩,⟨72094, by decide⟩,⟨72095, by decide⟩,⟨72096, by decide⟩,⟨72097, by decide⟩,⟨72098, by decide⟩,⟨72099, by decide⟩,⟨72100, by decide⟩,⟨72101, by decide⟩,⟨72102, by decide⟩,⟨72103, by decide⟩,⟨72104, by decide⟩,⟨72105, by decide⟩,⟨72106, by decide⟩]
def part5 : List (Fin 77381) := [⟨72107, by decide⟩,⟨72108, by decide⟩,⟨72109, by decide⟩,⟨72110, by decide⟩,⟨72111, by decide⟩,⟨72112, by decide⟩,⟨72113, by decide⟩,⟨72114, by decide⟩,⟨72115, by decide⟩,⟨72116, by decide⟩,⟨72117, by decide⟩,⟨72118, by decide⟩,⟨72119, by decide⟩,⟨72120, by decide⟩,⟨72121, by decide⟩,⟨72122, by decide⟩]
def part6 : List (Fin 77381) := [⟨72123, by decide⟩,⟨72124, by decide⟩,⟨72125, by decide⟩,⟨72126, by decide⟩,⟨72127, by decide⟩,⟨72128, by decide⟩,⟨72129, by decide⟩,⟨72130, by decide⟩,⟨72131, by decide⟩,⟨72132, by decide⟩,⟨72133, by decide⟩,⟨72134, by decide⟩,⟨72135, by decide⟩,⟨72136, by decide⟩,⟨72137, by decide⟩,⟨72138, by decide⟩]
def part7 : List (Fin 77381) := [⟨72139, by decide⟩,⟨72140, by decide⟩,⟨72141, by decide⟩,⟨72142, by decide⟩,⟨72143, by decide⟩,⟨72144, by decide⟩,⟨72145, by decide⟩,⟨72146, by decide⟩,⟨72147, by decide⟩,⟨72148, by decide⟩,⟨72149, by decide⟩,⟨72150, by decide⟩,⟨72151, by decide⟩,⟨72152, by decide⟩,⟨72153, by decide⟩,⟨72154, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72027 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72027 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_72027
