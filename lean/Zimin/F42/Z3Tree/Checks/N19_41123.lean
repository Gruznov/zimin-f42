import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41123`: IDs 41123 … 41250

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41123 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41123
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41123, by decide⟩,⟨41124, by decide⟩,⟨41125, by decide⟩,⟨41126, by decide⟩,⟨41127, by decide⟩,⟨41128, by decide⟩,⟨41129, by decide⟩,⟨41130, by decide⟩,⟨41131, by decide⟩,⟨41132, by decide⟩,⟨41133, by decide⟩,⟨41134, by decide⟩,⟨41135, by decide⟩,⟨41136, by decide⟩,⟨41137, by decide⟩,⟨41138, by decide⟩]
def part1 : List (Fin 77381) := [⟨41139, by decide⟩,⟨41140, by decide⟩,⟨41141, by decide⟩,⟨41142, by decide⟩,⟨41143, by decide⟩,⟨41144, by decide⟩,⟨41145, by decide⟩,⟨41146, by decide⟩,⟨41147, by decide⟩,⟨41148, by decide⟩,⟨41149, by decide⟩,⟨41150, by decide⟩,⟨41151, by decide⟩,⟨41152, by decide⟩,⟨41153, by decide⟩,⟨41154, by decide⟩]
def part2 : List (Fin 77381) := [⟨41155, by decide⟩,⟨41156, by decide⟩,⟨41157, by decide⟩,⟨41158, by decide⟩,⟨41159, by decide⟩,⟨41160, by decide⟩,⟨41161, by decide⟩,⟨41162, by decide⟩,⟨41163, by decide⟩,⟨41164, by decide⟩,⟨41165, by decide⟩,⟨41166, by decide⟩,⟨41167, by decide⟩,⟨41168, by decide⟩,⟨41169, by decide⟩,⟨41170, by decide⟩]
def part3 : List (Fin 77381) := [⟨41171, by decide⟩,⟨41172, by decide⟩,⟨41173, by decide⟩,⟨41174, by decide⟩,⟨41175, by decide⟩,⟨41176, by decide⟩,⟨41177, by decide⟩,⟨41178, by decide⟩,⟨41179, by decide⟩,⟨41180, by decide⟩,⟨41181, by decide⟩,⟨41182, by decide⟩,⟨41183, by decide⟩,⟨41184, by decide⟩,⟨41185, by decide⟩,⟨41186, by decide⟩]
def part4 : List (Fin 77381) := [⟨41187, by decide⟩,⟨41188, by decide⟩,⟨41189, by decide⟩,⟨41190, by decide⟩,⟨41191, by decide⟩,⟨41192, by decide⟩,⟨41193, by decide⟩,⟨41194, by decide⟩,⟨41195, by decide⟩,⟨41196, by decide⟩,⟨41197, by decide⟩,⟨41198, by decide⟩,⟨41199, by decide⟩,⟨41200, by decide⟩,⟨41201, by decide⟩,⟨41202, by decide⟩]
def part5 : List (Fin 77381) := [⟨41203, by decide⟩,⟨41204, by decide⟩,⟨41205, by decide⟩,⟨41206, by decide⟩,⟨41207, by decide⟩,⟨41208, by decide⟩,⟨41209, by decide⟩,⟨41210, by decide⟩,⟨41211, by decide⟩,⟨41212, by decide⟩,⟨41213, by decide⟩,⟨41214, by decide⟩,⟨41215, by decide⟩,⟨41216, by decide⟩,⟨41217, by decide⟩,⟨41218, by decide⟩]
def part6 : List (Fin 77381) := [⟨41219, by decide⟩,⟨41220, by decide⟩,⟨41221, by decide⟩,⟨41222, by decide⟩,⟨41223, by decide⟩,⟨41224, by decide⟩,⟨41225, by decide⟩,⟨41226, by decide⟩,⟨41227, by decide⟩,⟨41228, by decide⟩,⟨41229, by decide⟩,⟨41230, by decide⟩,⟨41231, by decide⟩,⟨41232, by decide⟩,⟨41233, by decide⟩,⟨41234, by decide⟩]
def part7 : List (Fin 77381) := [⟨41235, by decide⟩,⟨41236, by decide⟩,⟨41237, by decide⟩,⟨41238, by decide⟩,⟨41239, by decide⟩,⟨41240, by decide⟩,⟨41241, by decide⟩,⟨41242, by decide⟩,⟨41243, by decide⟩,⟨41244, by decide⟩,⟨41245, by decide⟩,⟨41246, by decide⟩,⟨41247, by decide⟩,⟨41248, by decide⟩,⟨41249, by decide⟩,⟨41250, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41123 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41123 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41123
