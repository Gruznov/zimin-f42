import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50131`: IDs 50131 … 50258

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50131 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50131
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50131, by decide⟩,⟨50132, by decide⟩,⟨50133, by decide⟩,⟨50134, by decide⟩,⟨50135, by decide⟩,⟨50136, by decide⟩,⟨50137, by decide⟩,⟨50138, by decide⟩,⟨50139, by decide⟩,⟨50140, by decide⟩,⟨50141, by decide⟩,⟨50142, by decide⟩,⟨50143, by decide⟩,⟨50144, by decide⟩,⟨50145, by decide⟩,⟨50146, by decide⟩]
def part1 : List (Fin 77381) := [⟨50147, by decide⟩,⟨50148, by decide⟩,⟨50149, by decide⟩,⟨50150, by decide⟩,⟨50151, by decide⟩,⟨50152, by decide⟩,⟨50153, by decide⟩,⟨50154, by decide⟩,⟨50155, by decide⟩,⟨50156, by decide⟩,⟨50157, by decide⟩,⟨50158, by decide⟩,⟨50159, by decide⟩,⟨50160, by decide⟩,⟨50161, by decide⟩,⟨50162, by decide⟩]
def part2 : List (Fin 77381) := [⟨50163, by decide⟩,⟨50164, by decide⟩,⟨50165, by decide⟩,⟨50166, by decide⟩,⟨50167, by decide⟩,⟨50168, by decide⟩,⟨50169, by decide⟩,⟨50170, by decide⟩,⟨50171, by decide⟩,⟨50172, by decide⟩,⟨50173, by decide⟩,⟨50174, by decide⟩,⟨50175, by decide⟩,⟨50176, by decide⟩,⟨50177, by decide⟩,⟨50178, by decide⟩]
def part3 : List (Fin 77381) := [⟨50179, by decide⟩,⟨50180, by decide⟩,⟨50181, by decide⟩,⟨50182, by decide⟩,⟨50183, by decide⟩,⟨50184, by decide⟩,⟨50185, by decide⟩,⟨50186, by decide⟩,⟨50187, by decide⟩,⟨50188, by decide⟩,⟨50189, by decide⟩,⟨50190, by decide⟩,⟨50191, by decide⟩,⟨50192, by decide⟩,⟨50193, by decide⟩,⟨50194, by decide⟩]
def part4 : List (Fin 77381) := [⟨50195, by decide⟩,⟨50196, by decide⟩,⟨50197, by decide⟩,⟨50198, by decide⟩,⟨50199, by decide⟩,⟨50200, by decide⟩,⟨50201, by decide⟩,⟨50202, by decide⟩,⟨50203, by decide⟩,⟨50204, by decide⟩,⟨50205, by decide⟩,⟨50206, by decide⟩,⟨50207, by decide⟩,⟨50208, by decide⟩,⟨50209, by decide⟩,⟨50210, by decide⟩]
def part5 : List (Fin 77381) := [⟨50211, by decide⟩,⟨50212, by decide⟩,⟨50213, by decide⟩,⟨50214, by decide⟩,⟨50215, by decide⟩,⟨50216, by decide⟩,⟨50217, by decide⟩,⟨50218, by decide⟩,⟨50219, by decide⟩,⟨50220, by decide⟩,⟨50221, by decide⟩,⟨50222, by decide⟩,⟨50223, by decide⟩,⟨50224, by decide⟩,⟨50225, by decide⟩,⟨50226, by decide⟩]
def part6 : List (Fin 77381) := [⟨50227, by decide⟩,⟨50228, by decide⟩,⟨50229, by decide⟩,⟨50230, by decide⟩,⟨50231, by decide⟩,⟨50232, by decide⟩,⟨50233, by decide⟩,⟨50234, by decide⟩,⟨50235, by decide⟩,⟨50236, by decide⟩,⟨50237, by decide⟩,⟨50238, by decide⟩,⟨50239, by decide⟩,⟨50240, by decide⟩,⟨50241, by decide⟩,⟨50242, by decide⟩]
def part7 : List (Fin 77381) := [⟨50243, by decide⟩,⟨50244, by decide⟩,⟨50245, by decide⟩,⟨50246, by decide⟩,⟨50247, by decide⟩,⟨50248, by decide⟩,⟨50249, by decide⟩,⟨50250, by decide⟩,⟨50251, by decide⟩,⟨50252, by decide⟩,⟨50253, by decide⟩,⟨50254, by decide⟩,⟨50255, by decide⟩,⟨50256, by decide⟩,⟨50257, by decide⟩,⟨50258, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50131 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50131 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50131
