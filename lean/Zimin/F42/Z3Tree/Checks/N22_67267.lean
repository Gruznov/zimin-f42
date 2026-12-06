import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67267`: IDs 67267 … 67394

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67267 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67267
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67267, by decide⟩,⟨67268, by decide⟩,⟨67269, by decide⟩,⟨67270, by decide⟩,⟨67271, by decide⟩,⟨67272, by decide⟩,⟨67273, by decide⟩,⟨67274, by decide⟩,⟨67275, by decide⟩,⟨67276, by decide⟩,⟨67277, by decide⟩,⟨67278, by decide⟩,⟨67279, by decide⟩,⟨67280, by decide⟩,⟨67281, by decide⟩,⟨67282, by decide⟩]
def part1 : List (Fin 77381) := [⟨67283, by decide⟩,⟨67284, by decide⟩,⟨67285, by decide⟩,⟨67286, by decide⟩,⟨67287, by decide⟩,⟨67288, by decide⟩,⟨67289, by decide⟩,⟨67290, by decide⟩,⟨67291, by decide⟩,⟨67292, by decide⟩,⟨67293, by decide⟩,⟨67294, by decide⟩,⟨67295, by decide⟩,⟨67296, by decide⟩,⟨67297, by decide⟩,⟨67298, by decide⟩]
def part2 : List (Fin 77381) := [⟨67299, by decide⟩,⟨67300, by decide⟩,⟨67301, by decide⟩,⟨67302, by decide⟩,⟨67303, by decide⟩,⟨67304, by decide⟩,⟨67305, by decide⟩,⟨67306, by decide⟩,⟨67307, by decide⟩,⟨67308, by decide⟩,⟨67309, by decide⟩,⟨67310, by decide⟩,⟨67311, by decide⟩,⟨67312, by decide⟩,⟨67313, by decide⟩,⟨67314, by decide⟩]
def part3 : List (Fin 77381) := [⟨67315, by decide⟩,⟨67316, by decide⟩,⟨67317, by decide⟩,⟨67318, by decide⟩,⟨67319, by decide⟩,⟨67320, by decide⟩,⟨67321, by decide⟩,⟨67322, by decide⟩,⟨67323, by decide⟩,⟨67324, by decide⟩,⟨67325, by decide⟩,⟨67326, by decide⟩,⟨67327, by decide⟩,⟨67328, by decide⟩,⟨67329, by decide⟩,⟨67330, by decide⟩]
def part4 : List (Fin 77381) := [⟨67331, by decide⟩,⟨67332, by decide⟩,⟨67333, by decide⟩,⟨67334, by decide⟩,⟨67335, by decide⟩,⟨67336, by decide⟩,⟨67337, by decide⟩,⟨67338, by decide⟩,⟨67339, by decide⟩,⟨67340, by decide⟩,⟨67341, by decide⟩,⟨67342, by decide⟩,⟨67343, by decide⟩,⟨67344, by decide⟩,⟨67345, by decide⟩,⟨67346, by decide⟩]
def part5 : List (Fin 77381) := [⟨67347, by decide⟩,⟨67348, by decide⟩,⟨67349, by decide⟩,⟨67350, by decide⟩,⟨67351, by decide⟩,⟨67352, by decide⟩,⟨67353, by decide⟩,⟨67354, by decide⟩,⟨67355, by decide⟩,⟨67356, by decide⟩,⟨67357, by decide⟩,⟨67358, by decide⟩,⟨67359, by decide⟩,⟨67360, by decide⟩,⟨67361, by decide⟩,⟨67362, by decide⟩]
def part6 : List (Fin 77381) := [⟨67363, by decide⟩,⟨67364, by decide⟩,⟨67365, by decide⟩,⟨67366, by decide⟩,⟨67367, by decide⟩,⟨67368, by decide⟩,⟨67369, by decide⟩,⟨67370, by decide⟩,⟨67371, by decide⟩,⟨67372, by decide⟩,⟨67373, by decide⟩,⟨67374, by decide⟩,⟨67375, by decide⟩,⟨67376, by decide⟩,⟨67377, by decide⟩,⟨67378, by decide⟩]
def part7 : List (Fin 77381) := [⟨67379, by decide⟩,⟨67380, by decide⟩,⟨67381, by decide⟩,⟨67382, by decide⟩,⟨67383, by decide⟩,⟨67384, by decide⟩,⟨67385, by decide⟩,⟨67386, by decide⟩,⟨67387, by decide⟩,⟨67388, by decide⟩,⟨67389, by decide⟩,⟨67390, by decide⟩,⟨67391, by decide⟩,⟨67392, by decide⟩,⟨67393, by decide⟩,⟨67394, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67267 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67267 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67267
