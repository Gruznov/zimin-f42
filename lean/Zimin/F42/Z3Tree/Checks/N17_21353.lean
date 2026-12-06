import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_21353`: IDs 21353 … 21480

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21353 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_21353
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21353, by decide⟩,⟨21354, by decide⟩,⟨21355, by decide⟩,⟨21356, by decide⟩,⟨21357, by decide⟩,⟨21358, by decide⟩,⟨21359, by decide⟩,⟨21360, by decide⟩,⟨21361, by decide⟩,⟨21362, by decide⟩,⟨21363, by decide⟩,⟨21364, by decide⟩,⟨21365, by decide⟩,⟨21366, by decide⟩,⟨21367, by decide⟩,⟨21368, by decide⟩]
def part1 : List (Fin 77381) := [⟨21369, by decide⟩,⟨21370, by decide⟩,⟨21371, by decide⟩,⟨21372, by decide⟩,⟨21373, by decide⟩,⟨21374, by decide⟩,⟨21375, by decide⟩,⟨21376, by decide⟩,⟨21377, by decide⟩,⟨21378, by decide⟩,⟨21379, by decide⟩,⟨21380, by decide⟩,⟨21381, by decide⟩,⟨21382, by decide⟩,⟨21383, by decide⟩,⟨21384, by decide⟩]
def part2 : List (Fin 77381) := [⟨21385, by decide⟩,⟨21386, by decide⟩,⟨21387, by decide⟩,⟨21388, by decide⟩,⟨21389, by decide⟩,⟨21390, by decide⟩,⟨21391, by decide⟩,⟨21392, by decide⟩,⟨21393, by decide⟩,⟨21394, by decide⟩,⟨21395, by decide⟩,⟨21396, by decide⟩,⟨21397, by decide⟩,⟨21398, by decide⟩,⟨21399, by decide⟩,⟨21400, by decide⟩]
def part3 : List (Fin 77381) := [⟨21401, by decide⟩,⟨21402, by decide⟩,⟨21403, by decide⟩,⟨21404, by decide⟩,⟨21405, by decide⟩,⟨21406, by decide⟩,⟨21407, by decide⟩,⟨21408, by decide⟩,⟨21409, by decide⟩,⟨21410, by decide⟩,⟨21411, by decide⟩,⟨21412, by decide⟩,⟨21413, by decide⟩,⟨21414, by decide⟩,⟨21415, by decide⟩,⟨21416, by decide⟩]
def part4 : List (Fin 77381) := [⟨21417, by decide⟩,⟨21418, by decide⟩,⟨21419, by decide⟩,⟨21420, by decide⟩,⟨21421, by decide⟩,⟨21422, by decide⟩,⟨21423, by decide⟩,⟨21424, by decide⟩,⟨21425, by decide⟩,⟨21426, by decide⟩,⟨21427, by decide⟩,⟨21428, by decide⟩,⟨21429, by decide⟩,⟨21430, by decide⟩,⟨21431, by decide⟩,⟨21432, by decide⟩]
def part5 : List (Fin 77381) := [⟨21433, by decide⟩,⟨21434, by decide⟩,⟨21435, by decide⟩,⟨21436, by decide⟩,⟨21437, by decide⟩,⟨21438, by decide⟩,⟨21439, by decide⟩,⟨21440, by decide⟩,⟨21441, by decide⟩,⟨21442, by decide⟩,⟨21443, by decide⟩,⟨21444, by decide⟩,⟨21445, by decide⟩,⟨21446, by decide⟩,⟨21447, by decide⟩,⟨21448, by decide⟩]
def part6 : List (Fin 77381) := [⟨21449, by decide⟩,⟨21450, by decide⟩,⟨21451, by decide⟩,⟨21452, by decide⟩,⟨21453, by decide⟩,⟨21454, by decide⟩,⟨21455, by decide⟩,⟨21456, by decide⟩,⟨21457, by decide⟩,⟨21458, by decide⟩,⟨21459, by decide⟩,⟨21460, by decide⟩,⟨21461, by decide⟩,⟨21462, by decide⟩,⟨21463, by decide⟩,⟨21464, by decide⟩]
def part7 : List (Fin 77381) := [⟨21465, by decide⟩,⟨21466, by decide⟩,⟨21467, by decide⟩,⟨21468, by decide⟩,⟨21469, by decide⟩,⟨21470, by decide⟩,⟨21471, by decide⟩,⟨21472, by decide⟩,⟨21473, by decide⟩,⟨21474, by decide⟩,⟨21475, by decide⟩,⟨21476, by decide⟩,⟨21477, by decide⟩,⟨21478, by decide⟩,⟨21479, by decide⟩,⟨21480, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21353 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21353 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_21353
