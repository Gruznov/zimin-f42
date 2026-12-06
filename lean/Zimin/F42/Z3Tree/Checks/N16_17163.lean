import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17163`: IDs 17163 … 17290

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17163 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17163
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17163, by decide⟩,⟨17164, by decide⟩,⟨17165, by decide⟩,⟨17166, by decide⟩,⟨17167, by decide⟩,⟨17168, by decide⟩,⟨17169, by decide⟩,⟨17170, by decide⟩,⟨17171, by decide⟩,⟨17172, by decide⟩,⟨17173, by decide⟩,⟨17174, by decide⟩,⟨17175, by decide⟩,⟨17176, by decide⟩,⟨17177, by decide⟩,⟨17178, by decide⟩]
def part1 : List (Fin 77381) := [⟨17179, by decide⟩,⟨17180, by decide⟩,⟨17181, by decide⟩,⟨17182, by decide⟩,⟨17183, by decide⟩,⟨17184, by decide⟩,⟨17185, by decide⟩,⟨17186, by decide⟩,⟨17187, by decide⟩,⟨17188, by decide⟩,⟨17189, by decide⟩,⟨17190, by decide⟩,⟨17191, by decide⟩,⟨17192, by decide⟩,⟨17193, by decide⟩,⟨17194, by decide⟩]
def part2 : List (Fin 77381) := [⟨17195, by decide⟩,⟨17196, by decide⟩,⟨17197, by decide⟩,⟨17198, by decide⟩,⟨17199, by decide⟩,⟨17200, by decide⟩,⟨17201, by decide⟩,⟨17202, by decide⟩,⟨17203, by decide⟩,⟨17204, by decide⟩,⟨17205, by decide⟩,⟨17206, by decide⟩,⟨17207, by decide⟩,⟨17208, by decide⟩,⟨17209, by decide⟩,⟨17210, by decide⟩]
def part3 : List (Fin 77381) := [⟨17211, by decide⟩,⟨17212, by decide⟩,⟨17213, by decide⟩,⟨17214, by decide⟩,⟨17215, by decide⟩,⟨17216, by decide⟩,⟨17217, by decide⟩,⟨17218, by decide⟩,⟨17219, by decide⟩,⟨17220, by decide⟩,⟨17221, by decide⟩,⟨17222, by decide⟩,⟨17223, by decide⟩,⟨17224, by decide⟩,⟨17225, by decide⟩,⟨17226, by decide⟩]
def part4 : List (Fin 77381) := [⟨17227, by decide⟩,⟨17228, by decide⟩,⟨17229, by decide⟩,⟨17230, by decide⟩,⟨17231, by decide⟩,⟨17232, by decide⟩,⟨17233, by decide⟩,⟨17234, by decide⟩,⟨17235, by decide⟩,⟨17236, by decide⟩,⟨17237, by decide⟩,⟨17238, by decide⟩,⟨17239, by decide⟩,⟨17240, by decide⟩,⟨17241, by decide⟩,⟨17242, by decide⟩]
def part5 : List (Fin 77381) := [⟨17243, by decide⟩,⟨17244, by decide⟩,⟨17245, by decide⟩,⟨17246, by decide⟩,⟨17247, by decide⟩,⟨17248, by decide⟩,⟨17249, by decide⟩,⟨17250, by decide⟩,⟨17251, by decide⟩,⟨17252, by decide⟩,⟨17253, by decide⟩,⟨17254, by decide⟩,⟨17255, by decide⟩,⟨17256, by decide⟩,⟨17257, by decide⟩,⟨17258, by decide⟩]
def part6 : List (Fin 77381) := [⟨17259, by decide⟩,⟨17260, by decide⟩,⟨17261, by decide⟩,⟨17262, by decide⟩,⟨17263, by decide⟩,⟨17264, by decide⟩,⟨17265, by decide⟩,⟨17266, by decide⟩,⟨17267, by decide⟩,⟨17268, by decide⟩,⟨17269, by decide⟩,⟨17270, by decide⟩,⟨17271, by decide⟩,⟨17272, by decide⟩,⟨17273, by decide⟩,⟨17274, by decide⟩]
def part7 : List (Fin 77381) := [⟨17275, by decide⟩,⟨17276, by decide⟩,⟨17277, by decide⟩,⟨17278, by decide⟩,⟨17279, by decide⟩,⟨17280, by decide⟩,⟨17281, by decide⟩,⟨17282, by decide⟩,⟨17283, by decide⟩,⟨17284, by decide⟩,⟨17285, by decide⟩,⟨17286, by decide⟩,⟨17287, by decide⟩,⟨17288, by decide⟩,⟨17289, by decide⟩,⟨17290, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17163 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17163 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17163
