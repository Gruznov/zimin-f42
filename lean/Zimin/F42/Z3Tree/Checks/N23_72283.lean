import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_72283`: IDs 72283 … 72390

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72283 108`, proved in 7 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_72283
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72283, by decide⟩,⟨72284, by decide⟩,⟨72285, by decide⟩,⟨72286, by decide⟩,⟨72287, by decide⟩,⟨72288, by decide⟩,⟨72289, by decide⟩,⟨72290, by decide⟩,⟨72291, by decide⟩,⟨72292, by decide⟩,⟨72293, by decide⟩,⟨72294, by decide⟩,⟨72295, by decide⟩,⟨72296, by decide⟩,⟨72297, by decide⟩,⟨72298, by decide⟩]
def part1 : List (Fin 77381) := [⟨72299, by decide⟩,⟨72300, by decide⟩,⟨72301, by decide⟩,⟨72302, by decide⟩,⟨72303, by decide⟩,⟨72304, by decide⟩,⟨72305, by decide⟩,⟨72306, by decide⟩,⟨72307, by decide⟩,⟨72308, by decide⟩,⟨72309, by decide⟩,⟨72310, by decide⟩,⟨72311, by decide⟩,⟨72312, by decide⟩,⟨72313, by decide⟩,⟨72314, by decide⟩]
def part2 : List (Fin 77381) := [⟨72315, by decide⟩,⟨72316, by decide⟩,⟨72317, by decide⟩,⟨72318, by decide⟩,⟨72319, by decide⟩,⟨72320, by decide⟩,⟨72321, by decide⟩,⟨72322, by decide⟩,⟨72323, by decide⟩,⟨72324, by decide⟩,⟨72325, by decide⟩,⟨72326, by decide⟩,⟨72327, by decide⟩,⟨72328, by decide⟩,⟨72329, by decide⟩,⟨72330, by decide⟩]
def part3 : List (Fin 77381) := [⟨72331, by decide⟩,⟨72332, by decide⟩,⟨72333, by decide⟩,⟨72334, by decide⟩,⟨72335, by decide⟩,⟨72336, by decide⟩,⟨72337, by decide⟩,⟨72338, by decide⟩,⟨72339, by decide⟩,⟨72340, by decide⟩,⟨72341, by decide⟩,⟨72342, by decide⟩,⟨72343, by decide⟩,⟨72344, by decide⟩,⟨72345, by decide⟩,⟨72346, by decide⟩]
def part4 : List (Fin 77381) := [⟨72347, by decide⟩,⟨72348, by decide⟩,⟨72349, by decide⟩,⟨72350, by decide⟩,⟨72351, by decide⟩,⟨72352, by decide⟩,⟨72353, by decide⟩,⟨72354, by decide⟩,⟨72355, by decide⟩,⟨72356, by decide⟩,⟨72357, by decide⟩,⟨72358, by decide⟩,⟨72359, by decide⟩,⟨72360, by decide⟩,⟨72361, by decide⟩,⟨72362, by decide⟩]
def part5 : List (Fin 77381) := [⟨72363, by decide⟩,⟨72364, by decide⟩,⟨72365, by decide⟩,⟨72366, by decide⟩,⟨72367, by decide⟩,⟨72368, by decide⟩,⟨72369, by decide⟩,⟨72370, by decide⟩,⟨72371, by decide⟩,⟨72372, by decide⟩,⟨72373, by decide⟩,⟨72374, by decide⟩,⟨72375, by decide⟩,⟨72376, by decide⟩,⟨72377, by decide⟩,⟨72378, by decide⟩]
def part6 : List (Fin 77381) := [⟨72379, by decide⟩,⟨72380, by decide⟩,⟨72381, by decide⟩,⟨72382, by decide⟩,⟨72383, by decide⟩,⟨72384, by decide⟩,⟨72385, by decide⟩,⟨72386, by decide⟩,⟨72387, by decide⟩,⟨72388, by decide⟩,⟨72389, by decide⟩,⟨72390, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([])))))))
theorem parts_exact : allParts = blockIds 72283 108 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72283 108) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([])))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([]))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([])))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ ([]))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ ([])))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ ([]))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 ([])).mpr ⟨part6_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_72283
