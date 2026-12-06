import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74055`: IDs 74055 … 74182

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74055 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74055
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74055, by decide⟩,⟨74056, by decide⟩,⟨74057, by decide⟩,⟨74058, by decide⟩,⟨74059, by decide⟩,⟨74060, by decide⟩,⟨74061, by decide⟩,⟨74062, by decide⟩,⟨74063, by decide⟩,⟨74064, by decide⟩,⟨74065, by decide⟩,⟨74066, by decide⟩,⟨74067, by decide⟩,⟨74068, by decide⟩,⟨74069, by decide⟩,⟨74070, by decide⟩]
def part1 : List (Fin 77381) := [⟨74071, by decide⟩,⟨74072, by decide⟩,⟨74073, by decide⟩,⟨74074, by decide⟩,⟨74075, by decide⟩,⟨74076, by decide⟩,⟨74077, by decide⟩,⟨74078, by decide⟩,⟨74079, by decide⟩,⟨74080, by decide⟩,⟨74081, by decide⟩,⟨74082, by decide⟩,⟨74083, by decide⟩,⟨74084, by decide⟩,⟨74085, by decide⟩,⟨74086, by decide⟩]
def part2 : List (Fin 77381) := [⟨74087, by decide⟩,⟨74088, by decide⟩,⟨74089, by decide⟩,⟨74090, by decide⟩,⟨74091, by decide⟩,⟨74092, by decide⟩,⟨74093, by decide⟩,⟨74094, by decide⟩,⟨74095, by decide⟩,⟨74096, by decide⟩,⟨74097, by decide⟩,⟨74098, by decide⟩,⟨74099, by decide⟩,⟨74100, by decide⟩,⟨74101, by decide⟩,⟨74102, by decide⟩]
def part3 : List (Fin 77381) := [⟨74103, by decide⟩,⟨74104, by decide⟩,⟨74105, by decide⟩,⟨74106, by decide⟩,⟨74107, by decide⟩,⟨74108, by decide⟩,⟨74109, by decide⟩,⟨74110, by decide⟩,⟨74111, by decide⟩,⟨74112, by decide⟩,⟨74113, by decide⟩,⟨74114, by decide⟩,⟨74115, by decide⟩,⟨74116, by decide⟩,⟨74117, by decide⟩,⟨74118, by decide⟩]
def part4 : List (Fin 77381) := [⟨74119, by decide⟩,⟨74120, by decide⟩,⟨74121, by decide⟩,⟨74122, by decide⟩,⟨74123, by decide⟩,⟨74124, by decide⟩,⟨74125, by decide⟩,⟨74126, by decide⟩,⟨74127, by decide⟩,⟨74128, by decide⟩,⟨74129, by decide⟩,⟨74130, by decide⟩,⟨74131, by decide⟩,⟨74132, by decide⟩,⟨74133, by decide⟩,⟨74134, by decide⟩]
def part5 : List (Fin 77381) := [⟨74135, by decide⟩,⟨74136, by decide⟩,⟨74137, by decide⟩,⟨74138, by decide⟩,⟨74139, by decide⟩,⟨74140, by decide⟩,⟨74141, by decide⟩,⟨74142, by decide⟩,⟨74143, by decide⟩,⟨74144, by decide⟩,⟨74145, by decide⟩,⟨74146, by decide⟩,⟨74147, by decide⟩,⟨74148, by decide⟩,⟨74149, by decide⟩,⟨74150, by decide⟩]
def part6 : List (Fin 77381) := [⟨74151, by decide⟩,⟨74152, by decide⟩,⟨74153, by decide⟩,⟨74154, by decide⟩,⟨74155, by decide⟩,⟨74156, by decide⟩,⟨74157, by decide⟩,⟨74158, by decide⟩,⟨74159, by decide⟩,⟨74160, by decide⟩,⟨74161, by decide⟩,⟨74162, by decide⟩,⟨74163, by decide⟩,⟨74164, by decide⟩,⟨74165, by decide⟩,⟨74166, by decide⟩]
def part7 : List (Fin 77381) := [⟨74167, by decide⟩,⟨74168, by decide⟩,⟨74169, by decide⟩,⟨74170, by decide⟩,⟨74171, by decide⟩,⟨74172, by decide⟩,⟨74173, by decide⟩,⟨74174, by decide⟩,⟨74175, by decide⟩,⟨74176, by decide⟩,⟨74177, by decide⟩,⟨74178, by decide⟩,⟨74179, by decide⟩,⟨74180, by decide⟩,⟨74181, by decide⟩,⟨74182, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74055 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74055 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74055
