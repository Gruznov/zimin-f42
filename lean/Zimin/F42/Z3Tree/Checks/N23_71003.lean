import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71003`: IDs 71003 … 71130

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71003 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71003
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71003, by decide⟩,⟨71004, by decide⟩,⟨71005, by decide⟩,⟨71006, by decide⟩,⟨71007, by decide⟩,⟨71008, by decide⟩,⟨71009, by decide⟩,⟨71010, by decide⟩,⟨71011, by decide⟩,⟨71012, by decide⟩,⟨71013, by decide⟩,⟨71014, by decide⟩,⟨71015, by decide⟩,⟨71016, by decide⟩,⟨71017, by decide⟩,⟨71018, by decide⟩]
def part1 : List (Fin 77381) := [⟨71019, by decide⟩,⟨71020, by decide⟩,⟨71021, by decide⟩,⟨71022, by decide⟩,⟨71023, by decide⟩,⟨71024, by decide⟩,⟨71025, by decide⟩,⟨71026, by decide⟩,⟨71027, by decide⟩,⟨71028, by decide⟩,⟨71029, by decide⟩,⟨71030, by decide⟩,⟨71031, by decide⟩,⟨71032, by decide⟩,⟨71033, by decide⟩,⟨71034, by decide⟩]
def part2 : List (Fin 77381) := [⟨71035, by decide⟩,⟨71036, by decide⟩,⟨71037, by decide⟩,⟨71038, by decide⟩,⟨71039, by decide⟩,⟨71040, by decide⟩,⟨71041, by decide⟩,⟨71042, by decide⟩,⟨71043, by decide⟩,⟨71044, by decide⟩,⟨71045, by decide⟩,⟨71046, by decide⟩,⟨71047, by decide⟩,⟨71048, by decide⟩,⟨71049, by decide⟩,⟨71050, by decide⟩]
def part3 : List (Fin 77381) := [⟨71051, by decide⟩,⟨71052, by decide⟩,⟨71053, by decide⟩,⟨71054, by decide⟩,⟨71055, by decide⟩,⟨71056, by decide⟩,⟨71057, by decide⟩,⟨71058, by decide⟩,⟨71059, by decide⟩,⟨71060, by decide⟩,⟨71061, by decide⟩,⟨71062, by decide⟩,⟨71063, by decide⟩,⟨71064, by decide⟩,⟨71065, by decide⟩,⟨71066, by decide⟩]
def part4 : List (Fin 77381) := [⟨71067, by decide⟩,⟨71068, by decide⟩,⟨71069, by decide⟩,⟨71070, by decide⟩,⟨71071, by decide⟩,⟨71072, by decide⟩,⟨71073, by decide⟩,⟨71074, by decide⟩,⟨71075, by decide⟩,⟨71076, by decide⟩,⟨71077, by decide⟩,⟨71078, by decide⟩,⟨71079, by decide⟩,⟨71080, by decide⟩,⟨71081, by decide⟩,⟨71082, by decide⟩]
def part5 : List (Fin 77381) := [⟨71083, by decide⟩,⟨71084, by decide⟩,⟨71085, by decide⟩,⟨71086, by decide⟩,⟨71087, by decide⟩,⟨71088, by decide⟩,⟨71089, by decide⟩,⟨71090, by decide⟩,⟨71091, by decide⟩,⟨71092, by decide⟩,⟨71093, by decide⟩,⟨71094, by decide⟩,⟨71095, by decide⟩,⟨71096, by decide⟩,⟨71097, by decide⟩,⟨71098, by decide⟩]
def part6 : List (Fin 77381) := [⟨71099, by decide⟩,⟨71100, by decide⟩,⟨71101, by decide⟩,⟨71102, by decide⟩,⟨71103, by decide⟩,⟨71104, by decide⟩,⟨71105, by decide⟩,⟨71106, by decide⟩,⟨71107, by decide⟩,⟨71108, by decide⟩,⟨71109, by decide⟩,⟨71110, by decide⟩,⟨71111, by decide⟩,⟨71112, by decide⟩,⟨71113, by decide⟩,⟨71114, by decide⟩]
def part7 : List (Fin 77381) := [⟨71115, by decide⟩,⟨71116, by decide⟩,⟨71117, by decide⟩,⟨71118, by decide⟩,⟨71119, by decide⟩,⟨71120, by decide⟩,⟨71121, by decide⟩,⟨71122, by decide⟩,⟨71123, by decide⟩,⟨71124, by decide⟩,⟨71125, by decide⟩,⟨71126, by decide⟩,⟨71127, by decide⟩,⟨71128, by decide⟩,⟨71129, by decide⟩,⟨71130, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71003 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71003 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71003
