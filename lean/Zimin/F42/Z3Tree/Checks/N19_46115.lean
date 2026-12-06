import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_46115`: IDs 46115 … 46242

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46115 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_46115
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46115, by decide⟩,⟨46116, by decide⟩,⟨46117, by decide⟩,⟨46118, by decide⟩,⟨46119, by decide⟩,⟨46120, by decide⟩,⟨46121, by decide⟩,⟨46122, by decide⟩,⟨46123, by decide⟩,⟨46124, by decide⟩,⟨46125, by decide⟩,⟨46126, by decide⟩,⟨46127, by decide⟩,⟨46128, by decide⟩,⟨46129, by decide⟩,⟨46130, by decide⟩]
def part1 : List (Fin 77381) := [⟨46131, by decide⟩,⟨46132, by decide⟩,⟨46133, by decide⟩,⟨46134, by decide⟩,⟨46135, by decide⟩,⟨46136, by decide⟩,⟨46137, by decide⟩,⟨46138, by decide⟩,⟨46139, by decide⟩,⟨46140, by decide⟩,⟨46141, by decide⟩,⟨46142, by decide⟩,⟨46143, by decide⟩,⟨46144, by decide⟩,⟨46145, by decide⟩,⟨46146, by decide⟩]
def part2 : List (Fin 77381) := [⟨46147, by decide⟩,⟨46148, by decide⟩,⟨46149, by decide⟩,⟨46150, by decide⟩,⟨46151, by decide⟩,⟨46152, by decide⟩,⟨46153, by decide⟩,⟨46154, by decide⟩,⟨46155, by decide⟩,⟨46156, by decide⟩,⟨46157, by decide⟩,⟨46158, by decide⟩,⟨46159, by decide⟩,⟨46160, by decide⟩,⟨46161, by decide⟩,⟨46162, by decide⟩]
def part3 : List (Fin 77381) := [⟨46163, by decide⟩,⟨46164, by decide⟩,⟨46165, by decide⟩,⟨46166, by decide⟩,⟨46167, by decide⟩,⟨46168, by decide⟩,⟨46169, by decide⟩,⟨46170, by decide⟩,⟨46171, by decide⟩,⟨46172, by decide⟩,⟨46173, by decide⟩,⟨46174, by decide⟩,⟨46175, by decide⟩,⟨46176, by decide⟩,⟨46177, by decide⟩,⟨46178, by decide⟩]
def part4 : List (Fin 77381) := [⟨46179, by decide⟩,⟨46180, by decide⟩,⟨46181, by decide⟩,⟨46182, by decide⟩,⟨46183, by decide⟩,⟨46184, by decide⟩,⟨46185, by decide⟩,⟨46186, by decide⟩,⟨46187, by decide⟩,⟨46188, by decide⟩,⟨46189, by decide⟩,⟨46190, by decide⟩,⟨46191, by decide⟩,⟨46192, by decide⟩,⟨46193, by decide⟩,⟨46194, by decide⟩]
def part5 : List (Fin 77381) := [⟨46195, by decide⟩,⟨46196, by decide⟩,⟨46197, by decide⟩,⟨46198, by decide⟩,⟨46199, by decide⟩,⟨46200, by decide⟩,⟨46201, by decide⟩,⟨46202, by decide⟩,⟨46203, by decide⟩,⟨46204, by decide⟩,⟨46205, by decide⟩,⟨46206, by decide⟩,⟨46207, by decide⟩,⟨46208, by decide⟩,⟨46209, by decide⟩,⟨46210, by decide⟩]
def part6 : List (Fin 77381) := [⟨46211, by decide⟩,⟨46212, by decide⟩,⟨46213, by decide⟩,⟨46214, by decide⟩,⟨46215, by decide⟩,⟨46216, by decide⟩,⟨46217, by decide⟩,⟨46218, by decide⟩,⟨46219, by decide⟩,⟨46220, by decide⟩,⟨46221, by decide⟩,⟨46222, by decide⟩,⟨46223, by decide⟩,⟨46224, by decide⟩,⟨46225, by decide⟩,⟨46226, by decide⟩]
def part7 : List (Fin 77381) := [⟨46227, by decide⟩,⟨46228, by decide⟩,⟨46229, by decide⟩,⟨46230, by decide⟩,⟨46231, by decide⟩,⟨46232, by decide⟩,⟨46233, by decide⟩,⟨46234, by decide⟩,⟨46235, by decide⟩,⟨46236, by decide⟩,⟨46237, by decide⟩,⟨46238, by decide⟩,⟨46239, by decide⟩,⟨46240, by decide⟩,⟨46241, by decide⟩,⟨46242, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46115 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46115 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_46115
