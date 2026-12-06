import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57115`: IDs 57115 … 57242

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57115 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57115
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57115, by decide⟩,⟨57116, by decide⟩,⟨57117, by decide⟩,⟨57118, by decide⟩,⟨57119, by decide⟩,⟨57120, by decide⟩,⟨57121, by decide⟩,⟨57122, by decide⟩,⟨57123, by decide⟩,⟨57124, by decide⟩,⟨57125, by decide⟩,⟨57126, by decide⟩,⟨57127, by decide⟩,⟨57128, by decide⟩,⟨57129, by decide⟩,⟨57130, by decide⟩]
def part1 : List (Fin 77381) := [⟨57131, by decide⟩,⟨57132, by decide⟩,⟨57133, by decide⟩,⟨57134, by decide⟩,⟨57135, by decide⟩,⟨57136, by decide⟩,⟨57137, by decide⟩,⟨57138, by decide⟩,⟨57139, by decide⟩,⟨57140, by decide⟩,⟨57141, by decide⟩,⟨57142, by decide⟩,⟨57143, by decide⟩,⟨57144, by decide⟩,⟨57145, by decide⟩,⟨57146, by decide⟩]
def part2 : List (Fin 77381) := [⟨57147, by decide⟩,⟨57148, by decide⟩,⟨57149, by decide⟩,⟨57150, by decide⟩,⟨57151, by decide⟩,⟨57152, by decide⟩,⟨57153, by decide⟩,⟨57154, by decide⟩,⟨57155, by decide⟩,⟨57156, by decide⟩,⟨57157, by decide⟩,⟨57158, by decide⟩,⟨57159, by decide⟩,⟨57160, by decide⟩,⟨57161, by decide⟩,⟨57162, by decide⟩]
def part3 : List (Fin 77381) := [⟨57163, by decide⟩,⟨57164, by decide⟩,⟨57165, by decide⟩,⟨57166, by decide⟩,⟨57167, by decide⟩,⟨57168, by decide⟩,⟨57169, by decide⟩,⟨57170, by decide⟩,⟨57171, by decide⟩,⟨57172, by decide⟩,⟨57173, by decide⟩,⟨57174, by decide⟩,⟨57175, by decide⟩,⟨57176, by decide⟩,⟨57177, by decide⟩,⟨57178, by decide⟩]
def part4 : List (Fin 77381) := [⟨57179, by decide⟩,⟨57180, by decide⟩,⟨57181, by decide⟩,⟨57182, by decide⟩,⟨57183, by decide⟩,⟨57184, by decide⟩,⟨57185, by decide⟩,⟨57186, by decide⟩,⟨57187, by decide⟩,⟨57188, by decide⟩,⟨57189, by decide⟩,⟨57190, by decide⟩,⟨57191, by decide⟩,⟨57192, by decide⟩,⟨57193, by decide⟩,⟨57194, by decide⟩]
def part5 : List (Fin 77381) := [⟨57195, by decide⟩,⟨57196, by decide⟩,⟨57197, by decide⟩,⟨57198, by decide⟩,⟨57199, by decide⟩,⟨57200, by decide⟩,⟨57201, by decide⟩,⟨57202, by decide⟩,⟨57203, by decide⟩,⟨57204, by decide⟩,⟨57205, by decide⟩,⟨57206, by decide⟩,⟨57207, by decide⟩,⟨57208, by decide⟩,⟨57209, by decide⟩,⟨57210, by decide⟩]
def part6 : List (Fin 77381) := [⟨57211, by decide⟩,⟨57212, by decide⟩,⟨57213, by decide⟩,⟨57214, by decide⟩,⟨57215, by decide⟩,⟨57216, by decide⟩,⟨57217, by decide⟩,⟨57218, by decide⟩,⟨57219, by decide⟩,⟨57220, by decide⟩,⟨57221, by decide⟩,⟨57222, by decide⟩,⟨57223, by decide⟩,⟨57224, by decide⟩,⟨57225, by decide⟩,⟨57226, by decide⟩]
def part7 : List (Fin 77381) := [⟨57227, by decide⟩,⟨57228, by decide⟩,⟨57229, by decide⟩,⟨57230, by decide⟩,⟨57231, by decide⟩,⟨57232, by decide⟩,⟨57233, by decide⟩,⟨57234, by decide⟩,⟨57235, by decide⟩,⟨57236, by decide⟩,⟨57237, by decide⟩,⟨57238, by decide⟩,⟨57239, by decide⟩,⟨57240, by decide⟩,⟨57241, by decide⟩,⟨57242, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57115 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57115 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57115
