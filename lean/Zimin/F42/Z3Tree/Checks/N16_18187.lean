import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18187`: IDs 18187 … 18314

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18187 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18187
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18187, by decide⟩,⟨18188, by decide⟩,⟨18189, by decide⟩,⟨18190, by decide⟩,⟨18191, by decide⟩,⟨18192, by decide⟩,⟨18193, by decide⟩,⟨18194, by decide⟩,⟨18195, by decide⟩,⟨18196, by decide⟩,⟨18197, by decide⟩,⟨18198, by decide⟩,⟨18199, by decide⟩,⟨18200, by decide⟩,⟨18201, by decide⟩,⟨18202, by decide⟩]
def part1 : List (Fin 77381) := [⟨18203, by decide⟩,⟨18204, by decide⟩,⟨18205, by decide⟩,⟨18206, by decide⟩,⟨18207, by decide⟩,⟨18208, by decide⟩,⟨18209, by decide⟩,⟨18210, by decide⟩,⟨18211, by decide⟩,⟨18212, by decide⟩,⟨18213, by decide⟩,⟨18214, by decide⟩,⟨18215, by decide⟩,⟨18216, by decide⟩,⟨18217, by decide⟩,⟨18218, by decide⟩]
def part2 : List (Fin 77381) := [⟨18219, by decide⟩,⟨18220, by decide⟩,⟨18221, by decide⟩,⟨18222, by decide⟩,⟨18223, by decide⟩,⟨18224, by decide⟩,⟨18225, by decide⟩,⟨18226, by decide⟩,⟨18227, by decide⟩,⟨18228, by decide⟩,⟨18229, by decide⟩,⟨18230, by decide⟩,⟨18231, by decide⟩,⟨18232, by decide⟩,⟨18233, by decide⟩,⟨18234, by decide⟩]
def part3 : List (Fin 77381) := [⟨18235, by decide⟩,⟨18236, by decide⟩,⟨18237, by decide⟩,⟨18238, by decide⟩,⟨18239, by decide⟩,⟨18240, by decide⟩,⟨18241, by decide⟩,⟨18242, by decide⟩,⟨18243, by decide⟩,⟨18244, by decide⟩,⟨18245, by decide⟩,⟨18246, by decide⟩,⟨18247, by decide⟩,⟨18248, by decide⟩,⟨18249, by decide⟩,⟨18250, by decide⟩]
def part4 : List (Fin 77381) := [⟨18251, by decide⟩,⟨18252, by decide⟩,⟨18253, by decide⟩,⟨18254, by decide⟩,⟨18255, by decide⟩,⟨18256, by decide⟩,⟨18257, by decide⟩,⟨18258, by decide⟩,⟨18259, by decide⟩,⟨18260, by decide⟩,⟨18261, by decide⟩,⟨18262, by decide⟩,⟨18263, by decide⟩,⟨18264, by decide⟩,⟨18265, by decide⟩,⟨18266, by decide⟩]
def part5 : List (Fin 77381) := [⟨18267, by decide⟩,⟨18268, by decide⟩,⟨18269, by decide⟩,⟨18270, by decide⟩,⟨18271, by decide⟩,⟨18272, by decide⟩,⟨18273, by decide⟩,⟨18274, by decide⟩,⟨18275, by decide⟩,⟨18276, by decide⟩,⟨18277, by decide⟩,⟨18278, by decide⟩,⟨18279, by decide⟩,⟨18280, by decide⟩,⟨18281, by decide⟩,⟨18282, by decide⟩]
def part6 : List (Fin 77381) := [⟨18283, by decide⟩,⟨18284, by decide⟩,⟨18285, by decide⟩,⟨18286, by decide⟩,⟨18287, by decide⟩,⟨18288, by decide⟩,⟨18289, by decide⟩,⟨18290, by decide⟩,⟨18291, by decide⟩,⟨18292, by decide⟩,⟨18293, by decide⟩,⟨18294, by decide⟩,⟨18295, by decide⟩,⟨18296, by decide⟩,⟨18297, by decide⟩,⟨18298, by decide⟩]
def part7 : List (Fin 77381) := [⟨18299, by decide⟩,⟨18300, by decide⟩,⟨18301, by decide⟩,⟨18302, by decide⟩,⟨18303, by decide⟩,⟨18304, by decide⟩,⟨18305, by decide⟩,⟨18306, by decide⟩,⟨18307, by decide⟩,⟨18308, by decide⟩,⟨18309, by decide⟩,⟨18310, by decide⟩,⟨18311, by decide⟩,⟨18312, by decide⟩,⟨18313, by decide⟩,⟨18314, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18187 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18187 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18187
