import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_76317`: IDs 76317 … 76444

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76317 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_76317
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76317, by decide⟩,⟨76318, by decide⟩,⟨76319, by decide⟩,⟨76320, by decide⟩,⟨76321, by decide⟩,⟨76322, by decide⟩,⟨76323, by decide⟩,⟨76324, by decide⟩,⟨76325, by decide⟩,⟨76326, by decide⟩,⟨76327, by decide⟩,⟨76328, by decide⟩,⟨76329, by decide⟩,⟨76330, by decide⟩,⟨76331, by decide⟩,⟨76332, by decide⟩]
def part1 : List (Fin 77381) := [⟨76333, by decide⟩,⟨76334, by decide⟩,⟨76335, by decide⟩,⟨76336, by decide⟩,⟨76337, by decide⟩,⟨76338, by decide⟩,⟨76339, by decide⟩,⟨76340, by decide⟩,⟨76341, by decide⟩,⟨76342, by decide⟩,⟨76343, by decide⟩,⟨76344, by decide⟩,⟨76345, by decide⟩,⟨76346, by decide⟩,⟨76347, by decide⟩,⟨76348, by decide⟩]
def part2 : List (Fin 77381) := [⟨76349, by decide⟩,⟨76350, by decide⟩,⟨76351, by decide⟩,⟨76352, by decide⟩,⟨76353, by decide⟩,⟨76354, by decide⟩,⟨76355, by decide⟩,⟨76356, by decide⟩,⟨76357, by decide⟩,⟨76358, by decide⟩,⟨76359, by decide⟩,⟨76360, by decide⟩,⟨76361, by decide⟩,⟨76362, by decide⟩,⟨76363, by decide⟩,⟨76364, by decide⟩]
def part3 : List (Fin 77381) := [⟨76365, by decide⟩,⟨76366, by decide⟩,⟨76367, by decide⟩,⟨76368, by decide⟩,⟨76369, by decide⟩,⟨76370, by decide⟩,⟨76371, by decide⟩,⟨76372, by decide⟩,⟨76373, by decide⟩,⟨76374, by decide⟩,⟨76375, by decide⟩,⟨76376, by decide⟩,⟨76377, by decide⟩,⟨76378, by decide⟩,⟨76379, by decide⟩,⟨76380, by decide⟩]
def part4 : List (Fin 77381) := [⟨76381, by decide⟩,⟨76382, by decide⟩,⟨76383, by decide⟩,⟨76384, by decide⟩,⟨76385, by decide⟩,⟨76386, by decide⟩,⟨76387, by decide⟩,⟨76388, by decide⟩,⟨76389, by decide⟩,⟨76390, by decide⟩,⟨76391, by decide⟩,⟨76392, by decide⟩,⟨76393, by decide⟩,⟨76394, by decide⟩,⟨76395, by decide⟩,⟨76396, by decide⟩]
def part5 : List (Fin 77381) := [⟨76397, by decide⟩,⟨76398, by decide⟩,⟨76399, by decide⟩,⟨76400, by decide⟩,⟨76401, by decide⟩,⟨76402, by decide⟩,⟨76403, by decide⟩,⟨76404, by decide⟩,⟨76405, by decide⟩,⟨76406, by decide⟩,⟨76407, by decide⟩,⟨76408, by decide⟩,⟨76409, by decide⟩,⟨76410, by decide⟩,⟨76411, by decide⟩,⟨76412, by decide⟩]
def part6 : List (Fin 77381) := [⟨76413, by decide⟩,⟨76414, by decide⟩,⟨76415, by decide⟩,⟨76416, by decide⟩,⟨76417, by decide⟩,⟨76418, by decide⟩,⟨76419, by decide⟩,⟨76420, by decide⟩,⟨76421, by decide⟩,⟨76422, by decide⟩,⟨76423, by decide⟩,⟨76424, by decide⟩,⟨76425, by decide⟩,⟨76426, by decide⟩,⟨76427, by decide⟩,⟨76428, by decide⟩]
def part7 : List (Fin 77381) := [⟨76429, by decide⟩,⟨76430, by decide⟩,⟨76431, by decide⟩,⟨76432, by decide⟩,⟨76433, by decide⟩,⟨76434, by decide⟩,⟨76435, by decide⟩,⟨76436, by decide⟩,⟨76437, by decide⟩,⟨76438, by decide⟩,⟨76439, by decide⟩,⟨76440, by decide⟩,⟨76441, by decide⟩,⟨76442, by decide⟩,⟨76443, by decide⟩,⟨76444, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76317 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76317 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_76317
