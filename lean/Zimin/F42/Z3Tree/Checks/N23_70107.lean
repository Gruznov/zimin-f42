import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70107`: IDs 70107 … 70234

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70107 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70107
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70107, by decide⟩,⟨70108, by decide⟩,⟨70109, by decide⟩,⟨70110, by decide⟩,⟨70111, by decide⟩,⟨70112, by decide⟩,⟨70113, by decide⟩,⟨70114, by decide⟩,⟨70115, by decide⟩,⟨70116, by decide⟩,⟨70117, by decide⟩,⟨70118, by decide⟩,⟨70119, by decide⟩,⟨70120, by decide⟩,⟨70121, by decide⟩,⟨70122, by decide⟩]
def part1 : List (Fin 77381) := [⟨70123, by decide⟩,⟨70124, by decide⟩,⟨70125, by decide⟩,⟨70126, by decide⟩,⟨70127, by decide⟩,⟨70128, by decide⟩,⟨70129, by decide⟩,⟨70130, by decide⟩,⟨70131, by decide⟩,⟨70132, by decide⟩,⟨70133, by decide⟩,⟨70134, by decide⟩,⟨70135, by decide⟩,⟨70136, by decide⟩,⟨70137, by decide⟩,⟨70138, by decide⟩]
def part2 : List (Fin 77381) := [⟨70139, by decide⟩,⟨70140, by decide⟩,⟨70141, by decide⟩,⟨70142, by decide⟩,⟨70143, by decide⟩,⟨70144, by decide⟩,⟨70145, by decide⟩,⟨70146, by decide⟩,⟨70147, by decide⟩,⟨70148, by decide⟩,⟨70149, by decide⟩,⟨70150, by decide⟩,⟨70151, by decide⟩,⟨70152, by decide⟩,⟨70153, by decide⟩,⟨70154, by decide⟩]
def part3 : List (Fin 77381) := [⟨70155, by decide⟩,⟨70156, by decide⟩,⟨70157, by decide⟩,⟨70158, by decide⟩,⟨70159, by decide⟩,⟨70160, by decide⟩,⟨70161, by decide⟩,⟨70162, by decide⟩,⟨70163, by decide⟩,⟨70164, by decide⟩,⟨70165, by decide⟩,⟨70166, by decide⟩,⟨70167, by decide⟩,⟨70168, by decide⟩,⟨70169, by decide⟩,⟨70170, by decide⟩]
def part4 : List (Fin 77381) := [⟨70171, by decide⟩,⟨70172, by decide⟩,⟨70173, by decide⟩,⟨70174, by decide⟩,⟨70175, by decide⟩,⟨70176, by decide⟩,⟨70177, by decide⟩,⟨70178, by decide⟩,⟨70179, by decide⟩,⟨70180, by decide⟩,⟨70181, by decide⟩,⟨70182, by decide⟩,⟨70183, by decide⟩,⟨70184, by decide⟩,⟨70185, by decide⟩,⟨70186, by decide⟩]
def part5 : List (Fin 77381) := [⟨70187, by decide⟩,⟨70188, by decide⟩,⟨70189, by decide⟩,⟨70190, by decide⟩,⟨70191, by decide⟩,⟨70192, by decide⟩,⟨70193, by decide⟩,⟨70194, by decide⟩,⟨70195, by decide⟩,⟨70196, by decide⟩,⟨70197, by decide⟩,⟨70198, by decide⟩,⟨70199, by decide⟩,⟨70200, by decide⟩,⟨70201, by decide⟩,⟨70202, by decide⟩]
def part6 : List (Fin 77381) := [⟨70203, by decide⟩,⟨70204, by decide⟩,⟨70205, by decide⟩,⟨70206, by decide⟩,⟨70207, by decide⟩,⟨70208, by decide⟩,⟨70209, by decide⟩,⟨70210, by decide⟩,⟨70211, by decide⟩,⟨70212, by decide⟩,⟨70213, by decide⟩,⟨70214, by decide⟩,⟨70215, by decide⟩,⟨70216, by decide⟩,⟨70217, by decide⟩,⟨70218, by decide⟩]
def part7 : List (Fin 77381) := [⟨70219, by decide⟩,⟨70220, by decide⟩,⟨70221, by decide⟩,⟨70222, by decide⟩,⟨70223, by decide⟩,⟨70224, by decide⟩,⟨70225, by decide⟩,⟨70226, by decide⟩,⟨70227, by decide⟩,⟨70228, by decide⟩,⟨70229, by decide⟩,⟨70230, by decide⟩,⟨70231, by decide⟩,⟨70232, by decide⟩,⟨70233, by decide⟩,⟨70234, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70107 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70107 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70107
