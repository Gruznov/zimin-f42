import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60443`: IDs 60443 … 60570

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60443 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60443
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60443, by decide⟩,⟨60444, by decide⟩,⟨60445, by decide⟩,⟨60446, by decide⟩,⟨60447, by decide⟩,⟨60448, by decide⟩,⟨60449, by decide⟩,⟨60450, by decide⟩,⟨60451, by decide⟩,⟨60452, by decide⟩,⟨60453, by decide⟩,⟨60454, by decide⟩,⟨60455, by decide⟩,⟨60456, by decide⟩,⟨60457, by decide⟩,⟨60458, by decide⟩]
def part1 : List (Fin 77381) := [⟨60459, by decide⟩,⟨60460, by decide⟩,⟨60461, by decide⟩,⟨60462, by decide⟩,⟨60463, by decide⟩,⟨60464, by decide⟩,⟨60465, by decide⟩,⟨60466, by decide⟩,⟨60467, by decide⟩,⟨60468, by decide⟩,⟨60469, by decide⟩,⟨60470, by decide⟩,⟨60471, by decide⟩,⟨60472, by decide⟩,⟨60473, by decide⟩,⟨60474, by decide⟩]
def part2 : List (Fin 77381) := [⟨60475, by decide⟩,⟨60476, by decide⟩,⟨60477, by decide⟩,⟨60478, by decide⟩,⟨60479, by decide⟩,⟨60480, by decide⟩,⟨60481, by decide⟩,⟨60482, by decide⟩,⟨60483, by decide⟩,⟨60484, by decide⟩,⟨60485, by decide⟩,⟨60486, by decide⟩,⟨60487, by decide⟩,⟨60488, by decide⟩,⟨60489, by decide⟩,⟨60490, by decide⟩]
def part3 : List (Fin 77381) := [⟨60491, by decide⟩,⟨60492, by decide⟩,⟨60493, by decide⟩,⟨60494, by decide⟩,⟨60495, by decide⟩,⟨60496, by decide⟩,⟨60497, by decide⟩,⟨60498, by decide⟩,⟨60499, by decide⟩,⟨60500, by decide⟩,⟨60501, by decide⟩,⟨60502, by decide⟩,⟨60503, by decide⟩,⟨60504, by decide⟩,⟨60505, by decide⟩,⟨60506, by decide⟩]
def part4 : List (Fin 77381) := [⟨60507, by decide⟩,⟨60508, by decide⟩,⟨60509, by decide⟩,⟨60510, by decide⟩,⟨60511, by decide⟩,⟨60512, by decide⟩,⟨60513, by decide⟩,⟨60514, by decide⟩,⟨60515, by decide⟩,⟨60516, by decide⟩,⟨60517, by decide⟩,⟨60518, by decide⟩,⟨60519, by decide⟩,⟨60520, by decide⟩,⟨60521, by decide⟩,⟨60522, by decide⟩]
def part5 : List (Fin 77381) := [⟨60523, by decide⟩,⟨60524, by decide⟩,⟨60525, by decide⟩,⟨60526, by decide⟩,⟨60527, by decide⟩,⟨60528, by decide⟩,⟨60529, by decide⟩,⟨60530, by decide⟩,⟨60531, by decide⟩,⟨60532, by decide⟩,⟨60533, by decide⟩,⟨60534, by decide⟩,⟨60535, by decide⟩,⟨60536, by decide⟩,⟨60537, by decide⟩,⟨60538, by decide⟩]
def part6 : List (Fin 77381) := [⟨60539, by decide⟩,⟨60540, by decide⟩,⟨60541, by decide⟩,⟨60542, by decide⟩,⟨60543, by decide⟩,⟨60544, by decide⟩,⟨60545, by decide⟩,⟨60546, by decide⟩,⟨60547, by decide⟩,⟨60548, by decide⟩,⟨60549, by decide⟩,⟨60550, by decide⟩,⟨60551, by decide⟩,⟨60552, by decide⟩,⟨60553, by decide⟩,⟨60554, by decide⟩]
def part7 : List (Fin 77381) := [⟨60555, by decide⟩,⟨60556, by decide⟩,⟨60557, by decide⟩,⟨60558, by decide⟩,⟨60559, by decide⟩,⟨60560, by decide⟩,⟨60561, by decide⟩,⟨60562, by decide⟩,⟨60563, by decide⟩,⟨60564, by decide⟩,⟨60565, by decide⟩,⟨60566, by decide⟩,⟨60567, by decide⟩,⟨60568, by decide⟩,⟨60569, by decide⟩,⟨60570, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60443 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60443 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60443
