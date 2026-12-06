import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49363`: IDs 49363 … 49490

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49363 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49363
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49363, by decide⟩,⟨49364, by decide⟩,⟨49365, by decide⟩,⟨49366, by decide⟩,⟨49367, by decide⟩,⟨49368, by decide⟩,⟨49369, by decide⟩,⟨49370, by decide⟩,⟨49371, by decide⟩,⟨49372, by decide⟩,⟨49373, by decide⟩,⟨49374, by decide⟩,⟨49375, by decide⟩,⟨49376, by decide⟩,⟨49377, by decide⟩,⟨49378, by decide⟩]
def part1 : List (Fin 77381) := [⟨49379, by decide⟩,⟨49380, by decide⟩,⟨49381, by decide⟩,⟨49382, by decide⟩,⟨49383, by decide⟩,⟨49384, by decide⟩,⟨49385, by decide⟩,⟨49386, by decide⟩,⟨49387, by decide⟩,⟨49388, by decide⟩,⟨49389, by decide⟩,⟨49390, by decide⟩,⟨49391, by decide⟩,⟨49392, by decide⟩,⟨49393, by decide⟩,⟨49394, by decide⟩]
def part2 : List (Fin 77381) := [⟨49395, by decide⟩,⟨49396, by decide⟩,⟨49397, by decide⟩,⟨49398, by decide⟩,⟨49399, by decide⟩,⟨49400, by decide⟩,⟨49401, by decide⟩,⟨49402, by decide⟩,⟨49403, by decide⟩,⟨49404, by decide⟩,⟨49405, by decide⟩,⟨49406, by decide⟩,⟨49407, by decide⟩,⟨49408, by decide⟩,⟨49409, by decide⟩,⟨49410, by decide⟩]
def part3 : List (Fin 77381) := [⟨49411, by decide⟩,⟨49412, by decide⟩,⟨49413, by decide⟩,⟨49414, by decide⟩,⟨49415, by decide⟩,⟨49416, by decide⟩,⟨49417, by decide⟩,⟨49418, by decide⟩,⟨49419, by decide⟩,⟨49420, by decide⟩,⟨49421, by decide⟩,⟨49422, by decide⟩,⟨49423, by decide⟩,⟨49424, by decide⟩,⟨49425, by decide⟩,⟨49426, by decide⟩]
def part4 : List (Fin 77381) := [⟨49427, by decide⟩,⟨49428, by decide⟩,⟨49429, by decide⟩,⟨49430, by decide⟩,⟨49431, by decide⟩,⟨49432, by decide⟩,⟨49433, by decide⟩,⟨49434, by decide⟩,⟨49435, by decide⟩,⟨49436, by decide⟩,⟨49437, by decide⟩,⟨49438, by decide⟩,⟨49439, by decide⟩,⟨49440, by decide⟩,⟨49441, by decide⟩,⟨49442, by decide⟩]
def part5 : List (Fin 77381) := [⟨49443, by decide⟩,⟨49444, by decide⟩,⟨49445, by decide⟩,⟨49446, by decide⟩,⟨49447, by decide⟩,⟨49448, by decide⟩,⟨49449, by decide⟩,⟨49450, by decide⟩,⟨49451, by decide⟩,⟨49452, by decide⟩,⟨49453, by decide⟩,⟨49454, by decide⟩,⟨49455, by decide⟩,⟨49456, by decide⟩,⟨49457, by decide⟩,⟨49458, by decide⟩]
def part6 : List (Fin 77381) := [⟨49459, by decide⟩,⟨49460, by decide⟩,⟨49461, by decide⟩,⟨49462, by decide⟩,⟨49463, by decide⟩,⟨49464, by decide⟩,⟨49465, by decide⟩,⟨49466, by decide⟩,⟨49467, by decide⟩,⟨49468, by decide⟩,⟨49469, by decide⟩,⟨49470, by decide⟩,⟨49471, by decide⟩,⟨49472, by decide⟩,⟨49473, by decide⟩,⟨49474, by decide⟩]
def part7 : List (Fin 77381) := [⟨49475, by decide⟩,⟨49476, by decide⟩,⟨49477, by decide⟩,⟨49478, by decide⟩,⟨49479, by decide⟩,⟨49480, by decide⟩,⟨49481, by decide⟩,⟨49482, by decide⟩,⟨49483, by decide⟩,⟨49484, by decide⟩,⟨49485, by decide⟩,⟨49486, by decide⟩,⟨49487, by decide⟩,⟨49488, by decide⟩,⟨49489, by decide⟩,⟨49490, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49363 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49363 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49363
