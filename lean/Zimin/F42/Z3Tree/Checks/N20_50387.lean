import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50387`: IDs 50387 … 50514

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50387 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50387
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50387, by decide⟩,⟨50388, by decide⟩,⟨50389, by decide⟩,⟨50390, by decide⟩,⟨50391, by decide⟩,⟨50392, by decide⟩,⟨50393, by decide⟩,⟨50394, by decide⟩,⟨50395, by decide⟩,⟨50396, by decide⟩,⟨50397, by decide⟩,⟨50398, by decide⟩,⟨50399, by decide⟩,⟨50400, by decide⟩,⟨50401, by decide⟩,⟨50402, by decide⟩]
def part1 : List (Fin 77381) := [⟨50403, by decide⟩,⟨50404, by decide⟩,⟨50405, by decide⟩,⟨50406, by decide⟩,⟨50407, by decide⟩,⟨50408, by decide⟩,⟨50409, by decide⟩,⟨50410, by decide⟩,⟨50411, by decide⟩,⟨50412, by decide⟩,⟨50413, by decide⟩,⟨50414, by decide⟩,⟨50415, by decide⟩,⟨50416, by decide⟩,⟨50417, by decide⟩,⟨50418, by decide⟩]
def part2 : List (Fin 77381) := [⟨50419, by decide⟩,⟨50420, by decide⟩,⟨50421, by decide⟩,⟨50422, by decide⟩,⟨50423, by decide⟩,⟨50424, by decide⟩,⟨50425, by decide⟩,⟨50426, by decide⟩,⟨50427, by decide⟩,⟨50428, by decide⟩,⟨50429, by decide⟩,⟨50430, by decide⟩,⟨50431, by decide⟩,⟨50432, by decide⟩,⟨50433, by decide⟩,⟨50434, by decide⟩]
def part3 : List (Fin 77381) := [⟨50435, by decide⟩,⟨50436, by decide⟩,⟨50437, by decide⟩,⟨50438, by decide⟩,⟨50439, by decide⟩,⟨50440, by decide⟩,⟨50441, by decide⟩,⟨50442, by decide⟩,⟨50443, by decide⟩,⟨50444, by decide⟩,⟨50445, by decide⟩,⟨50446, by decide⟩,⟨50447, by decide⟩,⟨50448, by decide⟩,⟨50449, by decide⟩,⟨50450, by decide⟩]
def part4 : List (Fin 77381) := [⟨50451, by decide⟩,⟨50452, by decide⟩,⟨50453, by decide⟩,⟨50454, by decide⟩,⟨50455, by decide⟩,⟨50456, by decide⟩,⟨50457, by decide⟩,⟨50458, by decide⟩,⟨50459, by decide⟩,⟨50460, by decide⟩,⟨50461, by decide⟩,⟨50462, by decide⟩,⟨50463, by decide⟩,⟨50464, by decide⟩,⟨50465, by decide⟩,⟨50466, by decide⟩]
def part5 : List (Fin 77381) := [⟨50467, by decide⟩,⟨50468, by decide⟩,⟨50469, by decide⟩,⟨50470, by decide⟩,⟨50471, by decide⟩,⟨50472, by decide⟩,⟨50473, by decide⟩,⟨50474, by decide⟩,⟨50475, by decide⟩,⟨50476, by decide⟩,⟨50477, by decide⟩,⟨50478, by decide⟩,⟨50479, by decide⟩,⟨50480, by decide⟩,⟨50481, by decide⟩,⟨50482, by decide⟩]
def part6 : List (Fin 77381) := [⟨50483, by decide⟩,⟨50484, by decide⟩,⟨50485, by decide⟩,⟨50486, by decide⟩,⟨50487, by decide⟩,⟨50488, by decide⟩,⟨50489, by decide⟩,⟨50490, by decide⟩,⟨50491, by decide⟩,⟨50492, by decide⟩,⟨50493, by decide⟩,⟨50494, by decide⟩,⟨50495, by decide⟩,⟨50496, by decide⟩,⟨50497, by decide⟩,⟨50498, by decide⟩]
def part7 : List (Fin 77381) := [⟨50499, by decide⟩,⟨50500, by decide⟩,⟨50501, by decide⟩,⟨50502, by decide⟩,⟨50503, by decide⟩,⟨50504, by decide⟩,⟨50505, by decide⟩,⟨50506, by decide⟩,⟨50507, by decide⟩,⟨50508, by decide⟩,⟨50509, by decide⟩,⟨50510, by decide⟩,⟨50511, by decide⟩,⟨50512, by decide⟩,⟨50513, by decide⟩,⟨50514, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50387 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50387 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50387
