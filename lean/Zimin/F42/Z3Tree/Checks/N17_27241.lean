import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27241`: IDs 27241 … 27368

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27241 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27241
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27241, by decide⟩,⟨27242, by decide⟩,⟨27243, by decide⟩,⟨27244, by decide⟩,⟨27245, by decide⟩,⟨27246, by decide⟩,⟨27247, by decide⟩,⟨27248, by decide⟩,⟨27249, by decide⟩,⟨27250, by decide⟩,⟨27251, by decide⟩,⟨27252, by decide⟩,⟨27253, by decide⟩,⟨27254, by decide⟩,⟨27255, by decide⟩,⟨27256, by decide⟩]
def part1 : List (Fin 77381) := [⟨27257, by decide⟩,⟨27258, by decide⟩,⟨27259, by decide⟩,⟨27260, by decide⟩,⟨27261, by decide⟩,⟨27262, by decide⟩,⟨27263, by decide⟩,⟨27264, by decide⟩,⟨27265, by decide⟩,⟨27266, by decide⟩,⟨27267, by decide⟩,⟨27268, by decide⟩,⟨27269, by decide⟩,⟨27270, by decide⟩,⟨27271, by decide⟩,⟨27272, by decide⟩]
def part2 : List (Fin 77381) := [⟨27273, by decide⟩,⟨27274, by decide⟩,⟨27275, by decide⟩,⟨27276, by decide⟩,⟨27277, by decide⟩,⟨27278, by decide⟩,⟨27279, by decide⟩,⟨27280, by decide⟩,⟨27281, by decide⟩,⟨27282, by decide⟩,⟨27283, by decide⟩,⟨27284, by decide⟩,⟨27285, by decide⟩,⟨27286, by decide⟩,⟨27287, by decide⟩,⟨27288, by decide⟩]
def part3 : List (Fin 77381) := [⟨27289, by decide⟩,⟨27290, by decide⟩,⟨27291, by decide⟩,⟨27292, by decide⟩,⟨27293, by decide⟩,⟨27294, by decide⟩,⟨27295, by decide⟩,⟨27296, by decide⟩,⟨27297, by decide⟩,⟨27298, by decide⟩,⟨27299, by decide⟩,⟨27300, by decide⟩,⟨27301, by decide⟩,⟨27302, by decide⟩,⟨27303, by decide⟩,⟨27304, by decide⟩]
def part4 : List (Fin 77381) := [⟨27305, by decide⟩,⟨27306, by decide⟩,⟨27307, by decide⟩,⟨27308, by decide⟩,⟨27309, by decide⟩,⟨27310, by decide⟩,⟨27311, by decide⟩,⟨27312, by decide⟩,⟨27313, by decide⟩,⟨27314, by decide⟩,⟨27315, by decide⟩,⟨27316, by decide⟩,⟨27317, by decide⟩,⟨27318, by decide⟩,⟨27319, by decide⟩,⟨27320, by decide⟩]
def part5 : List (Fin 77381) := [⟨27321, by decide⟩,⟨27322, by decide⟩,⟨27323, by decide⟩,⟨27324, by decide⟩,⟨27325, by decide⟩,⟨27326, by decide⟩,⟨27327, by decide⟩,⟨27328, by decide⟩,⟨27329, by decide⟩,⟨27330, by decide⟩,⟨27331, by decide⟩,⟨27332, by decide⟩,⟨27333, by decide⟩,⟨27334, by decide⟩,⟨27335, by decide⟩,⟨27336, by decide⟩]
def part6 : List (Fin 77381) := [⟨27337, by decide⟩,⟨27338, by decide⟩,⟨27339, by decide⟩,⟨27340, by decide⟩,⟨27341, by decide⟩,⟨27342, by decide⟩,⟨27343, by decide⟩,⟨27344, by decide⟩,⟨27345, by decide⟩,⟨27346, by decide⟩,⟨27347, by decide⟩,⟨27348, by decide⟩,⟨27349, by decide⟩,⟨27350, by decide⟩,⟨27351, by decide⟩,⟨27352, by decide⟩]
def part7 : List (Fin 77381) := [⟨27353, by decide⟩,⟨27354, by decide⟩,⟨27355, by decide⟩,⟨27356, by decide⟩,⟨27357, by decide⟩,⟨27358, by decide⟩,⟨27359, by decide⟩,⟨27360, by decide⟩,⟨27361, by decide⟩,⟨27362, by decide⟩,⟨27363, by decide⟩,⟨27364, by decide⟩,⟨27365, by decide⟩,⟨27366, by decide⟩,⟨27367, by decide⟩,⟨27368, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27241 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27241 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27241
