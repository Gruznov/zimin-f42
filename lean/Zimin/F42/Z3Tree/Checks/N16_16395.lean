import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16395`: IDs 16395 … 16522

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16395 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16395
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16395, by decide⟩,⟨16396, by decide⟩,⟨16397, by decide⟩,⟨16398, by decide⟩,⟨16399, by decide⟩,⟨16400, by decide⟩,⟨16401, by decide⟩,⟨16402, by decide⟩,⟨16403, by decide⟩,⟨16404, by decide⟩,⟨16405, by decide⟩,⟨16406, by decide⟩,⟨16407, by decide⟩,⟨16408, by decide⟩,⟨16409, by decide⟩,⟨16410, by decide⟩]
def part1 : List (Fin 77381) := [⟨16411, by decide⟩,⟨16412, by decide⟩,⟨16413, by decide⟩,⟨16414, by decide⟩,⟨16415, by decide⟩,⟨16416, by decide⟩,⟨16417, by decide⟩,⟨16418, by decide⟩,⟨16419, by decide⟩,⟨16420, by decide⟩,⟨16421, by decide⟩,⟨16422, by decide⟩,⟨16423, by decide⟩,⟨16424, by decide⟩,⟨16425, by decide⟩,⟨16426, by decide⟩]
def part2 : List (Fin 77381) := [⟨16427, by decide⟩,⟨16428, by decide⟩,⟨16429, by decide⟩,⟨16430, by decide⟩,⟨16431, by decide⟩,⟨16432, by decide⟩,⟨16433, by decide⟩,⟨16434, by decide⟩,⟨16435, by decide⟩,⟨16436, by decide⟩,⟨16437, by decide⟩,⟨16438, by decide⟩,⟨16439, by decide⟩,⟨16440, by decide⟩,⟨16441, by decide⟩,⟨16442, by decide⟩]
def part3 : List (Fin 77381) := [⟨16443, by decide⟩,⟨16444, by decide⟩,⟨16445, by decide⟩,⟨16446, by decide⟩,⟨16447, by decide⟩,⟨16448, by decide⟩,⟨16449, by decide⟩,⟨16450, by decide⟩,⟨16451, by decide⟩,⟨16452, by decide⟩,⟨16453, by decide⟩,⟨16454, by decide⟩,⟨16455, by decide⟩,⟨16456, by decide⟩,⟨16457, by decide⟩,⟨16458, by decide⟩]
def part4 : List (Fin 77381) := [⟨16459, by decide⟩,⟨16460, by decide⟩,⟨16461, by decide⟩,⟨16462, by decide⟩,⟨16463, by decide⟩,⟨16464, by decide⟩,⟨16465, by decide⟩,⟨16466, by decide⟩,⟨16467, by decide⟩,⟨16468, by decide⟩,⟨16469, by decide⟩,⟨16470, by decide⟩,⟨16471, by decide⟩,⟨16472, by decide⟩,⟨16473, by decide⟩,⟨16474, by decide⟩]
def part5 : List (Fin 77381) := [⟨16475, by decide⟩,⟨16476, by decide⟩,⟨16477, by decide⟩,⟨16478, by decide⟩,⟨16479, by decide⟩,⟨16480, by decide⟩,⟨16481, by decide⟩,⟨16482, by decide⟩,⟨16483, by decide⟩,⟨16484, by decide⟩,⟨16485, by decide⟩,⟨16486, by decide⟩,⟨16487, by decide⟩,⟨16488, by decide⟩,⟨16489, by decide⟩,⟨16490, by decide⟩]
def part6 : List (Fin 77381) := [⟨16491, by decide⟩,⟨16492, by decide⟩,⟨16493, by decide⟩,⟨16494, by decide⟩,⟨16495, by decide⟩,⟨16496, by decide⟩,⟨16497, by decide⟩,⟨16498, by decide⟩,⟨16499, by decide⟩,⟨16500, by decide⟩,⟨16501, by decide⟩,⟨16502, by decide⟩,⟨16503, by decide⟩,⟨16504, by decide⟩,⟨16505, by decide⟩,⟨16506, by decide⟩]
def part7 : List (Fin 77381) := [⟨16507, by decide⟩,⟨16508, by decide⟩,⟨16509, by decide⟩,⟨16510, by decide⟩,⟨16511, by decide⟩,⟨16512, by decide⟩,⟨16513, by decide⟩,⟨16514, by decide⟩,⟨16515, by decide⟩,⟨16516, by decide⟩,⟨16517, by decide⟩,⟨16518, by decide⟩,⟨16519, by decide⟩,⟨16520, by decide⟩,⟨16521, by decide⟩,⟨16522, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16395 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16395 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16395
