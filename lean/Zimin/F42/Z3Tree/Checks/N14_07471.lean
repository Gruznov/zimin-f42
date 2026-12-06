import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07471`: IDs 7471 … 7598

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7471 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07471
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7471, by decide⟩,⟨7472, by decide⟩,⟨7473, by decide⟩,⟨7474, by decide⟩,⟨7475, by decide⟩,⟨7476, by decide⟩,⟨7477, by decide⟩,⟨7478, by decide⟩,⟨7479, by decide⟩,⟨7480, by decide⟩,⟨7481, by decide⟩,⟨7482, by decide⟩,⟨7483, by decide⟩,⟨7484, by decide⟩,⟨7485, by decide⟩,⟨7486, by decide⟩]
def part1 : List (Fin 77381) := [⟨7487, by decide⟩,⟨7488, by decide⟩,⟨7489, by decide⟩,⟨7490, by decide⟩,⟨7491, by decide⟩,⟨7492, by decide⟩,⟨7493, by decide⟩,⟨7494, by decide⟩,⟨7495, by decide⟩,⟨7496, by decide⟩,⟨7497, by decide⟩,⟨7498, by decide⟩,⟨7499, by decide⟩,⟨7500, by decide⟩,⟨7501, by decide⟩,⟨7502, by decide⟩]
def part2 : List (Fin 77381) := [⟨7503, by decide⟩,⟨7504, by decide⟩,⟨7505, by decide⟩,⟨7506, by decide⟩,⟨7507, by decide⟩,⟨7508, by decide⟩,⟨7509, by decide⟩,⟨7510, by decide⟩,⟨7511, by decide⟩,⟨7512, by decide⟩,⟨7513, by decide⟩,⟨7514, by decide⟩,⟨7515, by decide⟩,⟨7516, by decide⟩,⟨7517, by decide⟩,⟨7518, by decide⟩]
def part3 : List (Fin 77381) := [⟨7519, by decide⟩,⟨7520, by decide⟩,⟨7521, by decide⟩,⟨7522, by decide⟩,⟨7523, by decide⟩,⟨7524, by decide⟩,⟨7525, by decide⟩,⟨7526, by decide⟩,⟨7527, by decide⟩,⟨7528, by decide⟩,⟨7529, by decide⟩,⟨7530, by decide⟩,⟨7531, by decide⟩,⟨7532, by decide⟩,⟨7533, by decide⟩,⟨7534, by decide⟩]
def part4 : List (Fin 77381) := [⟨7535, by decide⟩,⟨7536, by decide⟩,⟨7537, by decide⟩,⟨7538, by decide⟩,⟨7539, by decide⟩,⟨7540, by decide⟩,⟨7541, by decide⟩,⟨7542, by decide⟩,⟨7543, by decide⟩,⟨7544, by decide⟩,⟨7545, by decide⟩,⟨7546, by decide⟩,⟨7547, by decide⟩,⟨7548, by decide⟩,⟨7549, by decide⟩,⟨7550, by decide⟩]
def part5 : List (Fin 77381) := [⟨7551, by decide⟩,⟨7552, by decide⟩,⟨7553, by decide⟩,⟨7554, by decide⟩,⟨7555, by decide⟩,⟨7556, by decide⟩,⟨7557, by decide⟩,⟨7558, by decide⟩,⟨7559, by decide⟩,⟨7560, by decide⟩,⟨7561, by decide⟩,⟨7562, by decide⟩,⟨7563, by decide⟩,⟨7564, by decide⟩,⟨7565, by decide⟩,⟨7566, by decide⟩]
def part6 : List (Fin 77381) := [⟨7567, by decide⟩,⟨7568, by decide⟩,⟨7569, by decide⟩,⟨7570, by decide⟩,⟨7571, by decide⟩,⟨7572, by decide⟩,⟨7573, by decide⟩,⟨7574, by decide⟩,⟨7575, by decide⟩,⟨7576, by decide⟩,⟨7577, by decide⟩,⟨7578, by decide⟩,⟨7579, by decide⟩,⟨7580, by decide⟩,⟨7581, by decide⟩,⟨7582, by decide⟩]
def part7 : List (Fin 77381) := [⟨7583, by decide⟩,⟨7584, by decide⟩,⟨7585, by decide⟩,⟨7586, by decide⟩,⟨7587, by decide⟩,⟨7588, by decide⟩,⟨7589, by decide⟩,⟨7590, by decide⟩,⟨7591, by decide⟩,⟨7592, by decide⟩,⟨7593, by decide⟩,⟨7594, by decide⟩,⟨7595, by decide⟩,⟨7596, by decide⟩,⟨7597, by decide⟩,⟨7598, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7471 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7471 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07471
