import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43043`: IDs 43043 … 43170

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43043 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43043
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43043, by decide⟩,⟨43044, by decide⟩,⟨43045, by decide⟩,⟨43046, by decide⟩,⟨43047, by decide⟩,⟨43048, by decide⟩,⟨43049, by decide⟩,⟨43050, by decide⟩,⟨43051, by decide⟩,⟨43052, by decide⟩,⟨43053, by decide⟩,⟨43054, by decide⟩,⟨43055, by decide⟩,⟨43056, by decide⟩,⟨43057, by decide⟩,⟨43058, by decide⟩]
def part1 : List (Fin 77381) := [⟨43059, by decide⟩,⟨43060, by decide⟩,⟨43061, by decide⟩,⟨43062, by decide⟩,⟨43063, by decide⟩,⟨43064, by decide⟩,⟨43065, by decide⟩,⟨43066, by decide⟩,⟨43067, by decide⟩,⟨43068, by decide⟩,⟨43069, by decide⟩,⟨43070, by decide⟩,⟨43071, by decide⟩,⟨43072, by decide⟩,⟨43073, by decide⟩,⟨43074, by decide⟩]
def part2 : List (Fin 77381) := [⟨43075, by decide⟩,⟨43076, by decide⟩,⟨43077, by decide⟩,⟨43078, by decide⟩,⟨43079, by decide⟩,⟨43080, by decide⟩,⟨43081, by decide⟩,⟨43082, by decide⟩,⟨43083, by decide⟩,⟨43084, by decide⟩,⟨43085, by decide⟩,⟨43086, by decide⟩,⟨43087, by decide⟩,⟨43088, by decide⟩,⟨43089, by decide⟩,⟨43090, by decide⟩]
def part3 : List (Fin 77381) := [⟨43091, by decide⟩,⟨43092, by decide⟩,⟨43093, by decide⟩,⟨43094, by decide⟩,⟨43095, by decide⟩,⟨43096, by decide⟩,⟨43097, by decide⟩,⟨43098, by decide⟩,⟨43099, by decide⟩,⟨43100, by decide⟩,⟨43101, by decide⟩,⟨43102, by decide⟩,⟨43103, by decide⟩,⟨43104, by decide⟩,⟨43105, by decide⟩,⟨43106, by decide⟩]
def part4 : List (Fin 77381) := [⟨43107, by decide⟩,⟨43108, by decide⟩,⟨43109, by decide⟩,⟨43110, by decide⟩,⟨43111, by decide⟩,⟨43112, by decide⟩,⟨43113, by decide⟩,⟨43114, by decide⟩,⟨43115, by decide⟩,⟨43116, by decide⟩,⟨43117, by decide⟩,⟨43118, by decide⟩,⟨43119, by decide⟩,⟨43120, by decide⟩,⟨43121, by decide⟩,⟨43122, by decide⟩]
def part5 : List (Fin 77381) := [⟨43123, by decide⟩,⟨43124, by decide⟩,⟨43125, by decide⟩,⟨43126, by decide⟩,⟨43127, by decide⟩,⟨43128, by decide⟩,⟨43129, by decide⟩,⟨43130, by decide⟩,⟨43131, by decide⟩,⟨43132, by decide⟩,⟨43133, by decide⟩,⟨43134, by decide⟩,⟨43135, by decide⟩,⟨43136, by decide⟩,⟨43137, by decide⟩,⟨43138, by decide⟩]
def part6 : List (Fin 77381) := [⟨43139, by decide⟩,⟨43140, by decide⟩,⟨43141, by decide⟩,⟨43142, by decide⟩,⟨43143, by decide⟩,⟨43144, by decide⟩,⟨43145, by decide⟩,⟨43146, by decide⟩,⟨43147, by decide⟩,⟨43148, by decide⟩,⟨43149, by decide⟩,⟨43150, by decide⟩,⟨43151, by decide⟩,⟨43152, by decide⟩,⟨43153, by decide⟩,⟨43154, by decide⟩]
def part7 : List (Fin 77381) := [⟨43155, by decide⟩,⟨43156, by decide⟩,⟨43157, by decide⟩,⟨43158, by decide⟩,⟨43159, by decide⟩,⟨43160, by decide⟩,⟨43161, by decide⟩,⟨43162, by decide⟩,⟨43163, by decide⟩,⟨43164, by decide⟩,⟨43165, by decide⟩,⟨43166, by decide⟩,⟨43167, by decide⟩,⟨43168, by decide⟩,⟨43169, by decide⟩,⟨43170, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43043 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43043 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43043
