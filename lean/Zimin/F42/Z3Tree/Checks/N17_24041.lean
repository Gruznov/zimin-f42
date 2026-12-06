import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24041`: IDs 24041 … 24168

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24041 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24041
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24041, by decide⟩,⟨24042, by decide⟩,⟨24043, by decide⟩,⟨24044, by decide⟩,⟨24045, by decide⟩,⟨24046, by decide⟩,⟨24047, by decide⟩,⟨24048, by decide⟩,⟨24049, by decide⟩,⟨24050, by decide⟩,⟨24051, by decide⟩,⟨24052, by decide⟩,⟨24053, by decide⟩,⟨24054, by decide⟩,⟨24055, by decide⟩,⟨24056, by decide⟩]
def part1 : List (Fin 77381) := [⟨24057, by decide⟩,⟨24058, by decide⟩,⟨24059, by decide⟩,⟨24060, by decide⟩,⟨24061, by decide⟩,⟨24062, by decide⟩,⟨24063, by decide⟩,⟨24064, by decide⟩,⟨24065, by decide⟩,⟨24066, by decide⟩,⟨24067, by decide⟩,⟨24068, by decide⟩,⟨24069, by decide⟩,⟨24070, by decide⟩,⟨24071, by decide⟩,⟨24072, by decide⟩]
def part2 : List (Fin 77381) := [⟨24073, by decide⟩,⟨24074, by decide⟩,⟨24075, by decide⟩,⟨24076, by decide⟩,⟨24077, by decide⟩,⟨24078, by decide⟩,⟨24079, by decide⟩,⟨24080, by decide⟩,⟨24081, by decide⟩,⟨24082, by decide⟩,⟨24083, by decide⟩,⟨24084, by decide⟩,⟨24085, by decide⟩,⟨24086, by decide⟩,⟨24087, by decide⟩,⟨24088, by decide⟩]
def part3 : List (Fin 77381) := [⟨24089, by decide⟩,⟨24090, by decide⟩,⟨24091, by decide⟩,⟨24092, by decide⟩,⟨24093, by decide⟩,⟨24094, by decide⟩,⟨24095, by decide⟩,⟨24096, by decide⟩,⟨24097, by decide⟩,⟨24098, by decide⟩,⟨24099, by decide⟩,⟨24100, by decide⟩,⟨24101, by decide⟩,⟨24102, by decide⟩,⟨24103, by decide⟩,⟨24104, by decide⟩]
def part4 : List (Fin 77381) := [⟨24105, by decide⟩,⟨24106, by decide⟩,⟨24107, by decide⟩,⟨24108, by decide⟩,⟨24109, by decide⟩,⟨24110, by decide⟩,⟨24111, by decide⟩,⟨24112, by decide⟩,⟨24113, by decide⟩,⟨24114, by decide⟩,⟨24115, by decide⟩,⟨24116, by decide⟩,⟨24117, by decide⟩,⟨24118, by decide⟩,⟨24119, by decide⟩,⟨24120, by decide⟩]
def part5 : List (Fin 77381) := [⟨24121, by decide⟩,⟨24122, by decide⟩,⟨24123, by decide⟩,⟨24124, by decide⟩,⟨24125, by decide⟩,⟨24126, by decide⟩,⟨24127, by decide⟩,⟨24128, by decide⟩,⟨24129, by decide⟩,⟨24130, by decide⟩,⟨24131, by decide⟩,⟨24132, by decide⟩,⟨24133, by decide⟩,⟨24134, by decide⟩,⟨24135, by decide⟩,⟨24136, by decide⟩]
def part6 : List (Fin 77381) := [⟨24137, by decide⟩,⟨24138, by decide⟩,⟨24139, by decide⟩,⟨24140, by decide⟩,⟨24141, by decide⟩,⟨24142, by decide⟩,⟨24143, by decide⟩,⟨24144, by decide⟩,⟨24145, by decide⟩,⟨24146, by decide⟩,⟨24147, by decide⟩,⟨24148, by decide⟩,⟨24149, by decide⟩,⟨24150, by decide⟩,⟨24151, by decide⟩,⟨24152, by decide⟩]
def part7 : List (Fin 77381) := [⟨24153, by decide⟩,⟨24154, by decide⟩,⟨24155, by decide⟩,⟨24156, by decide⟩,⟨24157, by decide⟩,⟨24158, by decide⟩,⟨24159, by decide⟩,⟨24160, by decide⟩,⟨24161, by decide⟩,⟨24162, by decide⟩,⟨24163, by decide⟩,⟨24164, by decide⟩,⟨24165, by decide⟩,⟨24166, by decide⟩,⟨24167, by decide⟩,⟨24168, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24041 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24041 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24041
