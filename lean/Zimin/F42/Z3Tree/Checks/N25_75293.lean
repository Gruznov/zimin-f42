import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75293`: IDs 75293 … 75420

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75293 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75293
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75293, by decide⟩,⟨75294, by decide⟩,⟨75295, by decide⟩,⟨75296, by decide⟩,⟨75297, by decide⟩,⟨75298, by decide⟩,⟨75299, by decide⟩,⟨75300, by decide⟩,⟨75301, by decide⟩,⟨75302, by decide⟩,⟨75303, by decide⟩,⟨75304, by decide⟩,⟨75305, by decide⟩,⟨75306, by decide⟩,⟨75307, by decide⟩,⟨75308, by decide⟩]
def part1 : List (Fin 77381) := [⟨75309, by decide⟩,⟨75310, by decide⟩,⟨75311, by decide⟩,⟨75312, by decide⟩,⟨75313, by decide⟩,⟨75314, by decide⟩,⟨75315, by decide⟩,⟨75316, by decide⟩,⟨75317, by decide⟩,⟨75318, by decide⟩,⟨75319, by decide⟩,⟨75320, by decide⟩,⟨75321, by decide⟩,⟨75322, by decide⟩,⟨75323, by decide⟩,⟨75324, by decide⟩]
def part2 : List (Fin 77381) := [⟨75325, by decide⟩,⟨75326, by decide⟩,⟨75327, by decide⟩,⟨75328, by decide⟩,⟨75329, by decide⟩,⟨75330, by decide⟩,⟨75331, by decide⟩,⟨75332, by decide⟩,⟨75333, by decide⟩,⟨75334, by decide⟩,⟨75335, by decide⟩,⟨75336, by decide⟩,⟨75337, by decide⟩,⟨75338, by decide⟩,⟨75339, by decide⟩,⟨75340, by decide⟩]
def part3 : List (Fin 77381) := [⟨75341, by decide⟩,⟨75342, by decide⟩,⟨75343, by decide⟩,⟨75344, by decide⟩,⟨75345, by decide⟩,⟨75346, by decide⟩,⟨75347, by decide⟩,⟨75348, by decide⟩,⟨75349, by decide⟩,⟨75350, by decide⟩,⟨75351, by decide⟩,⟨75352, by decide⟩,⟨75353, by decide⟩,⟨75354, by decide⟩,⟨75355, by decide⟩,⟨75356, by decide⟩]
def part4 : List (Fin 77381) := [⟨75357, by decide⟩,⟨75358, by decide⟩,⟨75359, by decide⟩,⟨75360, by decide⟩,⟨75361, by decide⟩,⟨75362, by decide⟩,⟨75363, by decide⟩,⟨75364, by decide⟩,⟨75365, by decide⟩,⟨75366, by decide⟩,⟨75367, by decide⟩,⟨75368, by decide⟩,⟨75369, by decide⟩,⟨75370, by decide⟩,⟨75371, by decide⟩,⟨75372, by decide⟩]
def part5 : List (Fin 77381) := [⟨75373, by decide⟩,⟨75374, by decide⟩,⟨75375, by decide⟩,⟨75376, by decide⟩,⟨75377, by decide⟩,⟨75378, by decide⟩,⟨75379, by decide⟩,⟨75380, by decide⟩,⟨75381, by decide⟩,⟨75382, by decide⟩,⟨75383, by decide⟩,⟨75384, by decide⟩,⟨75385, by decide⟩,⟨75386, by decide⟩,⟨75387, by decide⟩,⟨75388, by decide⟩]
def part6 : List (Fin 77381) := [⟨75389, by decide⟩,⟨75390, by decide⟩,⟨75391, by decide⟩,⟨75392, by decide⟩,⟨75393, by decide⟩,⟨75394, by decide⟩,⟨75395, by decide⟩,⟨75396, by decide⟩,⟨75397, by decide⟩,⟨75398, by decide⟩,⟨75399, by decide⟩,⟨75400, by decide⟩,⟨75401, by decide⟩,⟨75402, by decide⟩,⟨75403, by decide⟩,⟨75404, by decide⟩]
def part7 : List (Fin 77381) := [⟨75405, by decide⟩,⟨75406, by decide⟩,⟨75407, by decide⟩,⟨75408, by decide⟩,⟨75409, by decide⟩,⟨75410, by decide⟩,⟨75411, by decide⟩,⟨75412, by decide⟩,⟨75413, by decide⟩,⟨75414, by decide⟩,⟨75415, by decide⟩,⟨75416, by decide⟩,⟨75417, by decide⟩,⟨75418, by decide⟩,⟨75419, by decide⟩,⟨75420, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75293 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75293 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75293
