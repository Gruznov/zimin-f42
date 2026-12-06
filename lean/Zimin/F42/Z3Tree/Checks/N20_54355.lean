import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_54355`: IDs 54355 … 54482

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54355 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_54355
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54355, by decide⟩,⟨54356, by decide⟩,⟨54357, by decide⟩,⟨54358, by decide⟩,⟨54359, by decide⟩,⟨54360, by decide⟩,⟨54361, by decide⟩,⟨54362, by decide⟩,⟨54363, by decide⟩,⟨54364, by decide⟩,⟨54365, by decide⟩,⟨54366, by decide⟩,⟨54367, by decide⟩,⟨54368, by decide⟩,⟨54369, by decide⟩,⟨54370, by decide⟩]
def part1 : List (Fin 77381) := [⟨54371, by decide⟩,⟨54372, by decide⟩,⟨54373, by decide⟩,⟨54374, by decide⟩,⟨54375, by decide⟩,⟨54376, by decide⟩,⟨54377, by decide⟩,⟨54378, by decide⟩,⟨54379, by decide⟩,⟨54380, by decide⟩,⟨54381, by decide⟩,⟨54382, by decide⟩,⟨54383, by decide⟩,⟨54384, by decide⟩,⟨54385, by decide⟩,⟨54386, by decide⟩]
def part2 : List (Fin 77381) := [⟨54387, by decide⟩,⟨54388, by decide⟩,⟨54389, by decide⟩,⟨54390, by decide⟩,⟨54391, by decide⟩,⟨54392, by decide⟩,⟨54393, by decide⟩,⟨54394, by decide⟩,⟨54395, by decide⟩,⟨54396, by decide⟩,⟨54397, by decide⟩,⟨54398, by decide⟩,⟨54399, by decide⟩,⟨54400, by decide⟩,⟨54401, by decide⟩,⟨54402, by decide⟩]
def part3 : List (Fin 77381) := [⟨54403, by decide⟩,⟨54404, by decide⟩,⟨54405, by decide⟩,⟨54406, by decide⟩,⟨54407, by decide⟩,⟨54408, by decide⟩,⟨54409, by decide⟩,⟨54410, by decide⟩,⟨54411, by decide⟩,⟨54412, by decide⟩,⟨54413, by decide⟩,⟨54414, by decide⟩,⟨54415, by decide⟩,⟨54416, by decide⟩,⟨54417, by decide⟩,⟨54418, by decide⟩]
def part4 : List (Fin 77381) := [⟨54419, by decide⟩,⟨54420, by decide⟩,⟨54421, by decide⟩,⟨54422, by decide⟩,⟨54423, by decide⟩,⟨54424, by decide⟩,⟨54425, by decide⟩,⟨54426, by decide⟩,⟨54427, by decide⟩,⟨54428, by decide⟩,⟨54429, by decide⟩,⟨54430, by decide⟩,⟨54431, by decide⟩,⟨54432, by decide⟩,⟨54433, by decide⟩,⟨54434, by decide⟩]
def part5 : List (Fin 77381) := [⟨54435, by decide⟩,⟨54436, by decide⟩,⟨54437, by decide⟩,⟨54438, by decide⟩,⟨54439, by decide⟩,⟨54440, by decide⟩,⟨54441, by decide⟩,⟨54442, by decide⟩,⟨54443, by decide⟩,⟨54444, by decide⟩,⟨54445, by decide⟩,⟨54446, by decide⟩,⟨54447, by decide⟩,⟨54448, by decide⟩,⟨54449, by decide⟩,⟨54450, by decide⟩]
def part6 : List (Fin 77381) := [⟨54451, by decide⟩,⟨54452, by decide⟩,⟨54453, by decide⟩,⟨54454, by decide⟩,⟨54455, by decide⟩,⟨54456, by decide⟩,⟨54457, by decide⟩,⟨54458, by decide⟩,⟨54459, by decide⟩,⟨54460, by decide⟩,⟨54461, by decide⟩,⟨54462, by decide⟩,⟨54463, by decide⟩,⟨54464, by decide⟩,⟨54465, by decide⟩,⟨54466, by decide⟩]
def part7 : List (Fin 77381) := [⟨54467, by decide⟩,⟨54468, by decide⟩,⟨54469, by decide⟩,⟨54470, by decide⟩,⟨54471, by decide⟩,⟨54472, by decide⟩,⟨54473, by decide⟩,⟨54474, by decide⟩,⟨54475, by decide⟩,⟨54476, by decide⟩,⟨54477, by decide⟩,⟨54478, by decide⟩,⟨54479, by decide⟩,⟨54480, by decide⟩,⟨54481, by decide⟩,⟨54482, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54355 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54355 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_54355
