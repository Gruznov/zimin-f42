import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75165`: IDs 75165 … 75292

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75165 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75165
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75165, by decide⟩,⟨75166, by decide⟩,⟨75167, by decide⟩,⟨75168, by decide⟩,⟨75169, by decide⟩,⟨75170, by decide⟩,⟨75171, by decide⟩,⟨75172, by decide⟩,⟨75173, by decide⟩,⟨75174, by decide⟩,⟨75175, by decide⟩,⟨75176, by decide⟩,⟨75177, by decide⟩,⟨75178, by decide⟩,⟨75179, by decide⟩,⟨75180, by decide⟩]
def part1 : List (Fin 77381) := [⟨75181, by decide⟩,⟨75182, by decide⟩,⟨75183, by decide⟩,⟨75184, by decide⟩,⟨75185, by decide⟩,⟨75186, by decide⟩,⟨75187, by decide⟩,⟨75188, by decide⟩,⟨75189, by decide⟩,⟨75190, by decide⟩,⟨75191, by decide⟩,⟨75192, by decide⟩,⟨75193, by decide⟩,⟨75194, by decide⟩,⟨75195, by decide⟩,⟨75196, by decide⟩]
def part2 : List (Fin 77381) := [⟨75197, by decide⟩,⟨75198, by decide⟩,⟨75199, by decide⟩,⟨75200, by decide⟩,⟨75201, by decide⟩,⟨75202, by decide⟩,⟨75203, by decide⟩,⟨75204, by decide⟩,⟨75205, by decide⟩,⟨75206, by decide⟩,⟨75207, by decide⟩,⟨75208, by decide⟩,⟨75209, by decide⟩,⟨75210, by decide⟩,⟨75211, by decide⟩,⟨75212, by decide⟩]
def part3 : List (Fin 77381) := [⟨75213, by decide⟩,⟨75214, by decide⟩,⟨75215, by decide⟩,⟨75216, by decide⟩,⟨75217, by decide⟩,⟨75218, by decide⟩,⟨75219, by decide⟩,⟨75220, by decide⟩,⟨75221, by decide⟩,⟨75222, by decide⟩,⟨75223, by decide⟩,⟨75224, by decide⟩,⟨75225, by decide⟩,⟨75226, by decide⟩,⟨75227, by decide⟩,⟨75228, by decide⟩]
def part4 : List (Fin 77381) := [⟨75229, by decide⟩,⟨75230, by decide⟩,⟨75231, by decide⟩,⟨75232, by decide⟩,⟨75233, by decide⟩,⟨75234, by decide⟩,⟨75235, by decide⟩,⟨75236, by decide⟩,⟨75237, by decide⟩,⟨75238, by decide⟩,⟨75239, by decide⟩,⟨75240, by decide⟩,⟨75241, by decide⟩,⟨75242, by decide⟩,⟨75243, by decide⟩,⟨75244, by decide⟩]
def part5 : List (Fin 77381) := [⟨75245, by decide⟩,⟨75246, by decide⟩,⟨75247, by decide⟩,⟨75248, by decide⟩,⟨75249, by decide⟩,⟨75250, by decide⟩,⟨75251, by decide⟩,⟨75252, by decide⟩,⟨75253, by decide⟩,⟨75254, by decide⟩,⟨75255, by decide⟩,⟨75256, by decide⟩,⟨75257, by decide⟩,⟨75258, by decide⟩,⟨75259, by decide⟩,⟨75260, by decide⟩]
def part6 : List (Fin 77381) := [⟨75261, by decide⟩,⟨75262, by decide⟩,⟨75263, by decide⟩,⟨75264, by decide⟩,⟨75265, by decide⟩,⟨75266, by decide⟩,⟨75267, by decide⟩,⟨75268, by decide⟩,⟨75269, by decide⟩,⟨75270, by decide⟩,⟨75271, by decide⟩,⟨75272, by decide⟩,⟨75273, by decide⟩,⟨75274, by decide⟩,⟨75275, by decide⟩,⟨75276, by decide⟩]
def part7 : List (Fin 77381) := [⟨75277, by decide⟩,⟨75278, by decide⟩,⟨75279, by decide⟩,⟨75280, by decide⟩,⟨75281, by decide⟩,⟨75282, by decide⟩,⟨75283, by decide⟩,⟨75284, by decide⟩,⟨75285, by decide⟩,⟨75286, by decide⟩,⟨75287, by decide⟩,⟨75288, by decide⟩,⟨75289, by decide⟩,⟨75290, by decide⟩,⟨75291, by decide⟩,⟨75292, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75165 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75165 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75165
