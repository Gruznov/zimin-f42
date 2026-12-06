import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22121`: IDs 22121 … 22248

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22121 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22121
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22121, by decide⟩,⟨22122, by decide⟩,⟨22123, by decide⟩,⟨22124, by decide⟩,⟨22125, by decide⟩,⟨22126, by decide⟩,⟨22127, by decide⟩,⟨22128, by decide⟩,⟨22129, by decide⟩,⟨22130, by decide⟩,⟨22131, by decide⟩,⟨22132, by decide⟩,⟨22133, by decide⟩,⟨22134, by decide⟩,⟨22135, by decide⟩,⟨22136, by decide⟩]
def part1 : List (Fin 77381) := [⟨22137, by decide⟩,⟨22138, by decide⟩,⟨22139, by decide⟩,⟨22140, by decide⟩,⟨22141, by decide⟩,⟨22142, by decide⟩,⟨22143, by decide⟩,⟨22144, by decide⟩,⟨22145, by decide⟩,⟨22146, by decide⟩,⟨22147, by decide⟩,⟨22148, by decide⟩,⟨22149, by decide⟩,⟨22150, by decide⟩,⟨22151, by decide⟩,⟨22152, by decide⟩]
def part2 : List (Fin 77381) := [⟨22153, by decide⟩,⟨22154, by decide⟩,⟨22155, by decide⟩,⟨22156, by decide⟩,⟨22157, by decide⟩,⟨22158, by decide⟩,⟨22159, by decide⟩,⟨22160, by decide⟩,⟨22161, by decide⟩,⟨22162, by decide⟩,⟨22163, by decide⟩,⟨22164, by decide⟩,⟨22165, by decide⟩,⟨22166, by decide⟩,⟨22167, by decide⟩,⟨22168, by decide⟩]
def part3 : List (Fin 77381) := [⟨22169, by decide⟩,⟨22170, by decide⟩,⟨22171, by decide⟩,⟨22172, by decide⟩,⟨22173, by decide⟩,⟨22174, by decide⟩,⟨22175, by decide⟩,⟨22176, by decide⟩,⟨22177, by decide⟩,⟨22178, by decide⟩,⟨22179, by decide⟩,⟨22180, by decide⟩,⟨22181, by decide⟩,⟨22182, by decide⟩,⟨22183, by decide⟩,⟨22184, by decide⟩]
def part4 : List (Fin 77381) := [⟨22185, by decide⟩,⟨22186, by decide⟩,⟨22187, by decide⟩,⟨22188, by decide⟩,⟨22189, by decide⟩,⟨22190, by decide⟩,⟨22191, by decide⟩,⟨22192, by decide⟩,⟨22193, by decide⟩,⟨22194, by decide⟩,⟨22195, by decide⟩,⟨22196, by decide⟩,⟨22197, by decide⟩,⟨22198, by decide⟩,⟨22199, by decide⟩,⟨22200, by decide⟩]
def part5 : List (Fin 77381) := [⟨22201, by decide⟩,⟨22202, by decide⟩,⟨22203, by decide⟩,⟨22204, by decide⟩,⟨22205, by decide⟩,⟨22206, by decide⟩,⟨22207, by decide⟩,⟨22208, by decide⟩,⟨22209, by decide⟩,⟨22210, by decide⟩,⟨22211, by decide⟩,⟨22212, by decide⟩,⟨22213, by decide⟩,⟨22214, by decide⟩,⟨22215, by decide⟩,⟨22216, by decide⟩]
def part6 : List (Fin 77381) := [⟨22217, by decide⟩,⟨22218, by decide⟩,⟨22219, by decide⟩,⟨22220, by decide⟩,⟨22221, by decide⟩,⟨22222, by decide⟩,⟨22223, by decide⟩,⟨22224, by decide⟩,⟨22225, by decide⟩,⟨22226, by decide⟩,⟨22227, by decide⟩,⟨22228, by decide⟩,⟨22229, by decide⟩,⟨22230, by decide⟩,⟨22231, by decide⟩,⟨22232, by decide⟩]
def part7 : List (Fin 77381) := [⟨22233, by decide⟩,⟨22234, by decide⟩,⟨22235, by decide⟩,⟨22236, by decide⟩,⟨22237, by decide⟩,⟨22238, by decide⟩,⟨22239, by decide⟩,⟨22240, by decide⟩,⟨22241, by decide⟩,⟨22242, by decide⟩,⟨22243, by decide⟩,⟨22244, by decide⟩,⟨22245, by decide⟩,⟨22246, by decide⟩,⟨22247, by decide⟩,⟨22248, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22121 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22121 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22121
