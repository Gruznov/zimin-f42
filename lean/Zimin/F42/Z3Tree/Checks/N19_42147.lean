import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42147`: IDs 42147 … 42274

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42147 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42147
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42147, by decide⟩,⟨42148, by decide⟩,⟨42149, by decide⟩,⟨42150, by decide⟩,⟨42151, by decide⟩,⟨42152, by decide⟩,⟨42153, by decide⟩,⟨42154, by decide⟩,⟨42155, by decide⟩,⟨42156, by decide⟩,⟨42157, by decide⟩,⟨42158, by decide⟩,⟨42159, by decide⟩,⟨42160, by decide⟩,⟨42161, by decide⟩,⟨42162, by decide⟩]
def part1 : List (Fin 77381) := [⟨42163, by decide⟩,⟨42164, by decide⟩,⟨42165, by decide⟩,⟨42166, by decide⟩,⟨42167, by decide⟩,⟨42168, by decide⟩,⟨42169, by decide⟩,⟨42170, by decide⟩,⟨42171, by decide⟩,⟨42172, by decide⟩,⟨42173, by decide⟩,⟨42174, by decide⟩,⟨42175, by decide⟩,⟨42176, by decide⟩,⟨42177, by decide⟩,⟨42178, by decide⟩]
def part2 : List (Fin 77381) := [⟨42179, by decide⟩,⟨42180, by decide⟩,⟨42181, by decide⟩,⟨42182, by decide⟩,⟨42183, by decide⟩,⟨42184, by decide⟩,⟨42185, by decide⟩,⟨42186, by decide⟩,⟨42187, by decide⟩,⟨42188, by decide⟩,⟨42189, by decide⟩,⟨42190, by decide⟩,⟨42191, by decide⟩,⟨42192, by decide⟩,⟨42193, by decide⟩,⟨42194, by decide⟩]
def part3 : List (Fin 77381) := [⟨42195, by decide⟩,⟨42196, by decide⟩,⟨42197, by decide⟩,⟨42198, by decide⟩,⟨42199, by decide⟩,⟨42200, by decide⟩,⟨42201, by decide⟩,⟨42202, by decide⟩,⟨42203, by decide⟩,⟨42204, by decide⟩,⟨42205, by decide⟩,⟨42206, by decide⟩,⟨42207, by decide⟩,⟨42208, by decide⟩,⟨42209, by decide⟩,⟨42210, by decide⟩]
def part4 : List (Fin 77381) := [⟨42211, by decide⟩,⟨42212, by decide⟩,⟨42213, by decide⟩,⟨42214, by decide⟩,⟨42215, by decide⟩,⟨42216, by decide⟩,⟨42217, by decide⟩,⟨42218, by decide⟩,⟨42219, by decide⟩,⟨42220, by decide⟩,⟨42221, by decide⟩,⟨42222, by decide⟩,⟨42223, by decide⟩,⟨42224, by decide⟩,⟨42225, by decide⟩,⟨42226, by decide⟩]
def part5 : List (Fin 77381) := [⟨42227, by decide⟩,⟨42228, by decide⟩,⟨42229, by decide⟩,⟨42230, by decide⟩,⟨42231, by decide⟩,⟨42232, by decide⟩,⟨42233, by decide⟩,⟨42234, by decide⟩,⟨42235, by decide⟩,⟨42236, by decide⟩,⟨42237, by decide⟩,⟨42238, by decide⟩,⟨42239, by decide⟩,⟨42240, by decide⟩,⟨42241, by decide⟩,⟨42242, by decide⟩]
def part6 : List (Fin 77381) := [⟨42243, by decide⟩,⟨42244, by decide⟩,⟨42245, by decide⟩,⟨42246, by decide⟩,⟨42247, by decide⟩,⟨42248, by decide⟩,⟨42249, by decide⟩,⟨42250, by decide⟩,⟨42251, by decide⟩,⟨42252, by decide⟩,⟨42253, by decide⟩,⟨42254, by decide⟩,⟨42255, by decide⟩,⟨42256, by decide⟩,⟨42257, by decide⟩,⟨42258, by decide⟩]
def part7 : List (Fin 77381) := [⟨42259, by decide⟩,⟨42260, by decide⟩,⟨42261, by decide⟩,⟨42262, by decide⟩,⟨42263, by decide⟩,⟨42264, by decide⟩,⟨42265, by decide⟩,⟨42266, by decide⟩,⟨42267, by decide⟩,⟨42268, by decide⟩,⟨42269, by decide⟩,⟨42270, by decide⟩,⟨42271, by decide⟩,⟨42272, by decide⟩,⟨42273, by decide⟩,⟨42274, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42147 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42147 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42147
