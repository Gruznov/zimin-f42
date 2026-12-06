import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73159`: IDs 73159 … 73286

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73159 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73159
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73159, by decide⟩,⟨73160, by decide⟩,⟨73161, by decide⟩,⟨73162, by decide⟩,⟨73163, by decide⟩,⟨73164, by decide⟩,⟨73165, by decide⟩,⟨73166, by decide⟩,⟨73167, by decide⟩,⟨73168, by decide⟩,⟨73169, by decide⟩,⟨73170, by decide⟩,⟨73171, by decide⟩,⟨73172, by decide⟩,⟨73173, by decide⟩,⟨73174, by decide⟩]
def part1 : List (Fin 77381) := [⟨73175, by decide⟩,⟨73176, by decide⟩,⟨73177, by decide⟩,⟨73178, by decide⟩,⟨73179, by decide⟩,⟨73180, by decide⟩,⟨73181, by decide⟩,⟨73182, by decide⟩,⟨73183, by decide⟩,⟨73184, by decide⟩,⟨73185, by decide⟩,⟨73186, by decide⟩,⟨73187, by decide⟩,⟨73188, by decide⟩,⟨73189, by decide⟩,⟨73190, by decide⟩]
def part2 : List (Fin 77381) := [⟨73191, by decide⟩,⟨73192, by decide⟩,⟨73193, by decide⟩,⟨73194, by decide⟩,⟨73195, by decide⟩,⟨73196, by decide⟩,⟨73197, by decide⟩,⟨73198, by decide⟩,⟨73199, by decide⟩,⟨73200, by decide⟩,⟨73201, by decide⟩,⟨73202, by decide⟩,⟨73203, by decide⟩,⟨73204, by decide⟩,⟨73205, by decide⟩,⟨73206, by decide⟩]
def part3 : List (Fin 77381) := [⟨73207, by decide⟩,⟨73208, by decide⟩,⟨73209, by decide⟩,⟨73210, by decide⟩,⟨73211, by decide⟩,⟨73212, by decide⟩,⟨73213, by decide⟩,⟨73214, by decide⟩,⟨73215, by decide⟩,⟨73216, by decide⟩,⟨73217, by decide⟩,⟨73218, by decide⟩,⟨73219, by decide⟩,⟨73220, by decide⟩,⟨73221, by decide⟩,⟨73222, by decide⟩]
def part4 : List (Fin 77381) := [⟨73223, by decide⟩,⟨73224, by decide⟩,⟨73225, by decide⟩,⟨73226, by decide⟩,⟨73227, by decide⟩,⟨73228, by decide⟩,⟨73229, by decide⟩,⟨73230, by decide⟩,⟨73231, by decide⟩,⟨73232, by decide⟩,⟨73233, by decide⟩,⟨73234, by decide⟩,⟨73235, by decide⟩,⟨73236, by decide⟩,⟨73237, by decide⟩,⟨73238, by decide⟩]
def part5 : List (Fin 77381) := [⟨73239, by decide⟩,⟨73240, by decide⟩,⟨73241, by decide⟩,⟨73242, by decide⟩,⟨73243, by decide⟩,⟨73244, by decide⟩,⟨73245, by decide⟩,⟨73246, by decide⟩,⟨73247, by decide⟩,⟨73248, by decide⟩,⟨73249, by decide⟩,⟨73250, by decide⟩,⟨73251, by decide⟩,⟨73252, by decide⟩,⟨73253, by decide⟩,⟨73254, by decide⟩]
def part6 : List (Fin 77381) := [⟨73255, by decide⟩,⟨73256, by decide⟩,⟨73257, by decide⟩,⟨73258, by decide⟩,⟨73259, by decide⟩,⟨73260, by decide⟩,⟨73261, by decide⟩,⟨73262, by decide⟩,⟨73263, by decide⟩,⟨73264, by decide⟩,⟨73265, by decide⟩,⟨73266, by decide⟩,⟨73267, by decide⟩,⟨73268, by decide⟩,⟨73269, by decide⟩,⟨73270, by decide⟩]
def part7 : List (Fin 77381) := [⟨73271, by decide⟩,⟨73272, by decide⟩,⟨73273, by decide⟩,⟨73274, by decide⟩,⟨73275, by decide⟩,⟨73276, by decide⟩,⟨73277, by decide⟩,⟨73278, by decide⟩,⟨73279, by decide⟩,⟨73280, by decide⟩,⟨73281, by decide⟩,⟨73282, by decide⟩,⟨73283, by decide⟩,⟨73284, by decide⟩,⟨73285, by decide⟩,⟨73286, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73159 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73159 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73159
