import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39075`: IDs 39075 … 39202

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39075 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39075
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39075, by decide⟩,⟨39076, by decide⟩,⟨39077, by decide⟩,⟨39078, by decide⟩,⟨39079, by decide⟩,⟨39080, by decide⟩,⟨39081, by decide⟩,⟨39082, by decide⟩,⟨39083, by decide⟩,⟨39084, by decide⟩,⟨39085, by decide⟩,⟨39086, by decide⟩,⟨39087, by decide⟩,⟨39088, by decide⟩,⟨39089, by decide⟩,⟨39090, by decide⟩]
def part1 : List (Fin 77381) := [⟨39091, by decide⟩,⟨39092, by decide⟩,⟨39093, by decide⟩,⟨39094, by decide⟩,⟨39095, by decide⟩,⟨39096, by decide⟩,⟨39097, by decide⟩,⟨39098, by decide⟩,⟨39099, by decide⟩,⟨39100, by decide⟩,⟨39101, by decide⟩,⟨39102, by decide⟩,⟨39103, by decide⟩,⟨39104, by decide⟩,⟨39105, by decide⟩,⟨39106, by decide⟩]
def part2 : List (Fin 77381) := [⟨39107, by decide⟩,⟨39108, by decide⟩,⟨39109, by decide⟩,⟨39110, by decide⟩,⟨39111, by decide⟩,⟨39112, by decide⟩,⟨39113, by decide⟩,⟨39114, by decide⟩,⟨39115, by decide⟩,⟨39116, by decide⟩,⟨39117, by decide⟩,⟨39118, by decide⟩,⟨39119, by decide⟩,⟨39120, by decide⟩,⟨39121, by decide⟩,⟨39122, by decide⟩]
def part3 : List (Fin 77381) := [⟨39123, by decide⟩,⟨39124, by decide⟩,⟨39125, by decide⟩,⟨39126, by decide⟩,⟨39127, by decide⟩,⟨39128, by decide⟩,⟨39129, by decide⟩,⟨39130, by decide⟩,⟨39131, by decide⟩,⟨39132, by decide⟩,⟨39133, by decide⟩,⟨39134, by decide⟩,⟨39135, by decide⟩,⟨39136, by decide⟩,⟨39137, by decide⟩,⟨39138, by decide⟩]
def part4 : List (Fin 77381) := [⟨39139, by decide⟩,⟨39140, by decide⟩,⟨39141, by decide⟩,⟨39142, by decide⟩,⟨39143, by decide⟩,⟨39144, by decide⟩,⟨39145, by decide⟩,⟨39146, by decide⟩,⟨39147, by decide⟩,⟨39148, by decide⟩,⟨39149, by decide⟩,⟨39150, by decide⟩,⟨39151, by decide⟩,⟨39152, by decide⟩,⟨39153, by decide⟩,⟨39154, by decide⟩]
def part5 : List (Fin 77381) := [⟨39155, by decide⟩,⟨39156, by decide⟩,⟨39157, by decide⟩,⟨39158, by decide⟩,⟨39159, by decide⟩,⟨39160, by decide⟩,⟨39161, by decide⟩,⟨39162, by decide⟩,⟨39163, by decide⟩,⟨39164, by decide⟩,⟨39165, by decide⟩,⟨39166, by decide⟩,⟨39167, by decide⟩,⟨39168, by decide⟩,⟨39169, by decide⟩,⟨39170, by decide⟩]
def part6 : List (Fin 77381) := [⟨39171, by decide⟩,⟨39172, by decide⟩,⟨39173, by decide⟩,⟨39174, by decide⟩,⟨39175, by decide⟩,⟨39176, by decide⟩,⟨39177, by decide⟩,⟨39178, by decide⟩,⟨39179, by decide⟩,⟨39180, by decide⟩,⟨39181, by decide⟩,⟨39182, by decide⟩,⟨39183, by decide⟩,⟨39184, by decide⟩,⟨39185, by decide⟩,⟨39186, by decide⟩]
def part7 : List (Fin 77381) := [⟨39187, by decide⟩,⟨39188, by decide⟩,⟨39189, by decide⟩,⟨39190, by decide⟩,⟨39191, by decide⟩,⟨39192, by decide⟩,⟨39193, by decide⟩,⟨39194, by decide⟩,⟨39195, by decide⟩,⟨39196, by decide⟩,⟨39197, by decide⟩,⟨39198, by decide⟩,⟨39199, by decide⟩,⟨39200, by decide⟩,⟨39201, by decide⟩,⟨39202, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39075 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39075 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39075
