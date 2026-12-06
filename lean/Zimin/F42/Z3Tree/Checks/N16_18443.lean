import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18443`: IDs 18443 … 18570

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18443 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18443
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18443, by decide⟩,⟨18444, by decide⟩,⟨18445, by decide⟩,⟨18446, by decide⟩,⟨18447, by decide⟩,⟨18448, by decide⟩,⟨18449, by decide⟩,⟨18450, by decide⟩,⟨18451, by decide⟩,⟨18452, by decide⟩,⟨18453, by decide⟩,⟨18454, by decide⟩,⟨18455, by decide⟩,⟨18456, by decide⟩,⟨18457, by decide⟩,⟨18458, by decide⟩]
def part1 : List (Fin 77381) := [⟨18459, by decide⟩,⟨18460, by decide⟩,⟨18461, by decide⟩,⟨18462, by decide⟩,⟨18463, by decide⟩,⟨18464, by decide⟩,⟨18465, by decide⟩,⟨18466, by decide⟩,⟨18467, by decide⟩,⟨18468, by decide⟩,⟨18469, by decide⟩,⟨18470, by decide⟩,⟨18471, by decide⟩,⟨18472, by decide⟩,⟨18473, by decide⟩,⟨18474, by decide⟩]
def part2 : List (Fin 77381) := [⟨18475, by decide⟩,⟨18476, by decide⟩,⟨18477, by decide⟩,⟨18478, by decide⟩,⟨18479, by decide⟩,⟨18480, by decide⟩,⟨18481, by decide⟩,⟨18482, by decide⟩,⟨18483, by decide⟩,⟨18484, by decide⟩,⟨18485, by decide⟩,⟨18486, by decide⟩,⟨18487, by decide⟩,⟨18488, by decide⟩,⟨18489, by decide⟩,⟨18490, by decide⟩]
def part3 : List (Fin 77381) := [⟨18491, by decide⟩,⟨18492, by decide⟩,⟨18493, by decide⟩,⟨18494, by decide⟩,⟨18495, by decide⟩,⟨18496, by decide⟩,⟨18497, by decide⟩,⟨18498, by decide⟩,⟨18499, by decide⟩,⟨18500, by decide⟩,⟨18501, by decide⟩,⟨18502, by decide⟩,⟨18503, by decide⟩,⟨18504, by decide⟩,⟨18505, by decide⟩,⟨18506, by decide⟩]
def part4 : List (Fin 77381) := [⟨18507, by decide⟩,⟨18508, by decide⟩,⟨18509, by decide⟩,⟨18510, by decide⟩,⟨18511, by decide⟩,⟨18512, by decide⟩,⟨18513, by decide⟩,⟨18514, by decide⟩,⟨18515, by decide⟩,⟨18516, by decide⟩,⟨18517, by decide⟩,⟨18518, by decide⟩,⟨18519, by decide⟩,⟨18520, by decide⟩,⟨18521, by decide⟩,⟨18522, by decide⟩]
def part5 : List (Fin 77381) := [⟨18523, by decide⟩,⟨18524, by decide⟩,⟨18525, by decide⟩,⟨18526, by decide⟩,⟨18527, by decide⟩,⟨18528, by decide⟩,⟨18529, by decide⟩,⟨18530, by decide⟩,⟨18531, by decide⟩,⟨18532, by decide⟩,⟨18533, by decide⟩,⟨18534, by decide⟩,⟨18535, by decide⟩,⟨18536, by decide⟩,⟨18537, by decide⟩,⟨18538, by decide⟩]
def part6 : List (Fin 77381) := [⟨18539, by decide⟩,⟨18540, by decide⟩,⟨18541, by decide⟩,⟨18542, by decide⟩,⟨18543, by decide⟩,⟨18544, by decide⟩,⟨18545, by decide⟩,⟨18546, by decide⟩,⟨18547, by decide⟩,⟨18548, by decide⟩,⟨18549, by decide⟩,⟨18550, by decide⟩,⟨18551, by decide⟩,⟨18552, by decide⟩,⟨18553, by decide⟩,⟨18554, by decide⟩]
def part7 : List (Fin 77381) := [⟨18555, by decide⟩,⟨18556, by decide⟩,⟨18557, by decide⟩,⟨18558, by decide⟩,⟨18559, by decide⟩,⟨18560, by decide⟩,⟨18561, by decide⟩,⟨18562, by decide⟩,⟨18563, by decide⟩,⟨18564, by decide⟩,⟨18565, by decide⟩,⟨18566, by decide⟩,⟨18567, by decide⟩,⟨18568, by decide⟩,⟨18569, by decide⟩,⟨18570, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18443 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18443 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18443
