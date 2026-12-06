import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53459`: IDs 53459 … 53586

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53459 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53459
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53459, by decide⟩,⟨53460, by decide⟩,⟨53461, by decide⟩,⟨53462, by decide⟩,⟨53463, by decide⟩,⟨53464, by decide⟩,⟨53465, by decide⟩,⟨53466, by decide⟩,⟨53467, by decide⟩,⟨53468, by decide⟩,⟨53469, by decide⟩,⟨53470, by decide⟩,⟨53471, by decide⟩,⟨53472, by decide⟩,⟨53473, by decide⟩,⟨53474, by decide⟩]
def part1 : List (Fin 77381) := [⟨53475, by decide⟩,⟨53476, by decide⟩,⟨53477, by decide⟩,⟨53478, by decide⟩,⟨53479, by decide⟩,⟨53480, by decide⟩,⟨53481, by decide⟩,⟨53482, by decide⟩,⟨53483, by decide⟩,⟨53484, by decide⟩,⟨53485, by decide⟩,⟨53486, by decide⟩,⟨53487, by decide⟩,⟨53488, by decide⟩,⟨53489, by decide⟩,⟨53490, by decide⟩]
def part2 : List (Fin 77381) := [⟨53491, by decide⟩,⟨53492, by decide⟩,⟨53493, by decide⟩,⟨53494, by decide⟩,⟨53495, by decide⟩,⟨53496, by decide⟩,⟨53497, by decide⟩,⟨53498, by decide⟩,⟨53499, by decide⟩,⟨53500, by decide⟩,⟨53501, by decide⟩,⟨53502, by decide⟩,⟨53503, by decide⟩,⟨53504, by decide⟩,⟨53505, by decide⟩,⟨53506, by decide⟩]
def part3 : List (Fin 77381) := [⟨53507, by decide⟩,⟨53508, by decide⟩,⟨53509, by decide⟩,⟨53510, by decide⟩,⟨53511, by decide⟩,⟨53512, by decide⟩,⟨53513, by decide⟩,⟨53514, by decide⟩,⟨53515, by decide⟩,⟨53516, by decide⟩,⟨53517, by decide⟩,⟨53518, by decide⟩,⟨53519, by decide⟩,⟨53520, by decide⟩,⟨53521, by decide⟩,⟨53522, by decide⟩]
def part4 : List (Fin 77381) := [⟨53523, by decide⟩,⟨53524, by decide⟩,⟨53525, by decide⟩,⟨53526, by decide⟩,⟨53527, by decide⟩,⟨53528, by decide⟩,⟨53529, by decide⟩,⟨53530, by decide⟩,⟨53531, by decide⟩,⟨53532, by decide⟩,⟨53533, by decide⟩,⟨53534, by decide⟩,⟨53535, by decide⟩,⟨53536, by decide⟩,⟨53537, by decide⟩,⟨53538, by decide⟩]
def part5 : List (Fin 77381) := [⟨53539, by decide⟩,⟨53540, by decide⟩,⟨53541, by decide⟩,⟨53542, by decide⟩,⟨53543, by decide⟩,⟨53544, by decide⟩,⟨53545, by decide⟩,⟨53546, by decide⟩,⟨53547, by decide⟩,⟨53548, by decide⟩,⟨53549, by decide⟩,⟨53550, by decide⟩,⟨53551, by decide⟩,⟨53552, by decide⟩,⟨53553, by decide⟩,⟨53554, by decide⟩]
def part6 : List (Fin 77381) := [⟨53555, by decide⟩,⟨53556, by decide⟩,⟨53557, by decide⟩,⟨53558, by decide⟩,⟨53559, by decide⟩,⟨53560, by decide⟩,⟨53561, by decide⟩,⟨53562, by decide⟩,⟨53563, by decide⟩,⟨53564, by decide⟩,⟨53565, by decide⟩,⟨53566, by decide⟩,⟨53567, by decide⟩,⟨53568, by decide⟩,⟨53569, by decide⟩,⟨53570, by decide⟩]
def part7 : List (Fin 77381) := [⟨53571, by decide⟩,⟨53572, by decide⟩,⟨53573, by decide⟩,⟨53574, by decide⟩,⟨53575, by decide⟩,⟨53576, by decide⟩,⟨53577, by decide⟩,⟨53578, by decide⟩,⟨53579, by decide⟩,⟨53580, by decide⟩,⟨53581, by decide⟩,⟨53582, by decide⟩,⟨53583, by decide⟩,⟨53584, by decide⟩,⟨53585, by decide⟩,⟨53586, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53459 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53459 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53459
