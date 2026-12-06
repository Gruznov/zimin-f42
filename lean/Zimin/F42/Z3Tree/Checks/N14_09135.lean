import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09135`: IDs 9135 … 9262

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9135 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09135
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9135, by decide⟩,⟨9136, by decide⟩,⟨9137, by decide⟩,⟨9138, by decide⟩,⟨9139, by decide⟩,⟨9140, by decide⟩,⟨9141, by decide⟩,⟨9142, by decide⟩,⟨9143, by decide⟩,⟨9144, by decide⟩,⟨9145, by decide⟩,⟨9146, by decide⟩,⟨9147, by decide⟩,⟨9148, by decide⟩,⟨9149, by decide⟩,⟨9150, by decide⟩]
def part1 : List (Fin 77381) := [⟨9151, by decide⟩,⟨9152, by decide⟩,⟨9153, by decide⟩,⟨9154, by decide⟩,⟨9155, by decide⟩,⟨9156, by decide⟩,⟨9157, by decide⟩,⟨9158, by decide⟩,⟨9159, by decide⟩,⟨9160, by decide⟩,⟨9161, by decide⟩,⟨9162, by decide⟩,⟨9163, by decide⟩,⟨9164, by decide⟩,⟨9165, by decide⟩,⟨9166, by decide⟩]
def part2 : List (Fin 77381) := [⟨9167, by decide⟩,⟨9168, by decide⟩,⟨9169, by decide⟩,⟨9170, by decide⟩,⟨9171, by decide⟩,⟨9172, by decide⟩,⟨9173, by decide⟩,⟨9174, by decide⟩,⟨9175, by decide⟩,⟨9176, by decide⟩,⟨9177, by decide⟩,⟨9178, by decide⟩,⟨9179, by decide⟩,⟨9180, by decide⟩,⟨9181, by decide⟩,⟨9182, by decide⟩]
def part3 : List (Fin 77381) := [⟨9183, by decide⟩,⟨9184, by decide⟩,⟨9185, by decide⟩,⟨9186, by decide⟩,⟨9187, by decide⟩,⟨9188, by decide⟩,⟨9189, by decide⟩,⟨9190, by decide⟩,⟨9191, by decide⟩,⟨9192, by decide⟩,⟨9193, by decide⟩,⟨9194, by decide⟩,⟨9195, by decide⟩,⟨9196, by decide⟩,⟨9197, by decide⟩,⟨9198, by decide⟩]
def part4 : List (Fin 77381) := [⟨9199, by decide⟩,⟨9200, by decide⟩,⟨9201, by decide⟩,⟨9202, by decide⟩,⟨9203, by decide⟩,⟨9204, by decide⟩,⟨9205, by decide⟩,⟨9206, by decide⟩,⟨9207, by decide⟩,⟨9208, by decide⟩,⟨9209, by decide⟩,⟨9210, by decide⟩,⟨9211, by decide⟩,⟨9212, by decide⟩,⟨9213, by decide⟩,⟨9214, by decide⟩]
def part5 : List (Fin 77381) := [⟨9215, by decide⟩,⟨9216, by decide⟩,⟨9217, by decide⟩,⟨9218, by decide⟩,⟨9219, by decide⟩,⟨9220, by decide⟩,⟨9221, by decide⟩,⟨9222, by decide⟩,⟨9223, by decide⟩,⟨9224, by decide⟩,⟨9225, by decide⟩,⟨9226, by decide⟩,⟨9227, by decide⟩,⟨9228, by decide⟩,⟨9229, by decide⟩,⟨9230, by decide⟩]
def part6 : List (Fin 77381) := [⟨9231, by decide⟩,⟨9232, by decide⟩,⟨9233, by decide⟩,⟨9234, by decide⟩,⟨9235, by decide⟩,⟨9236, by decide⟩,⟨9237, by decide⟩,⟨9238, by decide⟩,⟨9239, by decide⟩,⟨9240, by decide⟩,⟨9241, by decide⟩,⟨9242, by decide⟩,⟨9243, by decide⟩,⟨9244, by decide⟩,⟨9245, by decide⟩,⟨9246, by decide⟩]
def part7 : List (Fin 77381) := [⟨9247, by decide⟩,⟨9248, by decide⟩,⟨9249, by decide⟩,⟨9250, by decide⟩,⟨9251, by decide⟩,⟨9252, by decide⟩,⟨9253, by decide⟩,⟨9254, by decide⟩,⟨9255, by decide⟩,⟨9256, by decide⟩,⟨9257, by decide⟩,⟨9258, by decide⟩,⟨9259, by decide⟩,⟨9260, by decide⟩,⟨9261, by decide⟩,⟨9262, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9135 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9135 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09135
