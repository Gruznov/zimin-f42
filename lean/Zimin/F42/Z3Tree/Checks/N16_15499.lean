import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_15499`: IDs 15499 … 15626

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 15499 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_15499
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨15499, by decide⟩,⟨15500, by decide⟩,⟨15501, by decide⟩,⟨15502, by decide⟩,⟨15503, by decide⟩,⟨15504, by decide⟩,⟨15505, by decide⟩,⟨15506, by decide⟩,⟨15507, by decide⟩,⟨15508, by decide⟩,⟨15509, by decide⟩,⟨15510, by decide⟩,⟨15511, by decide⟩,⟨15512, by decide⟩,⟨15513, by decide⟩,⟨15514, by decide⟩]
def part1 : List (Fin 77381) := [⟨15515, by decide⟩,⟨15516, by decide⟩,⟨15517, by decide⟩,⟨15518, by decide⟩,⟨15519, by decide⟩,⟨15520, by decide⟩,⟨15521, by decide⟩,⟨15522, by decide⟩,⟨15523, by decide⟩,⟨15524, by decide⟩,⟨15525, by decide⟩,⟨15526, by decide⟩,⟨15527, by decide⟩,⟨15528, by decide⟩,⟨15529, by decide⟩,⟨15530, by decide⟩]
def part2 : List (Fin 77381) := [⟨15531, by decide⟩,⟨15532, by decide⟩,⟨15533, by decide⟩,⟨15534, by decide⟩,⟨15535, by decide⟩,⟨15536, by decide⟩,⟨15537, by decide⟩,⟨15538, by decide⟩,⟨15539, by decide⟩,⟨15540, by decide⟩,⟨15541, by decide⟩,⟨15542, by decide⟩,⟨15543, by decide⟩,⟨15544, by decide⟩,⟨15545, by decide⟩,⟨15546, by decide⟩]
def part3 : List (Fin 77381) := [⟨15547, by decide⟩,⟨15548, by decide⟩,⟨15549, by decide⟩,⟨15550, by decide⟩,⟨15551, by decide⟩,⟨15552, by decide⟩,⟨15553, by decide⟩,⟨15554, by decide⟩,⟨15555, by decide⟩,⟨15556, by decide⟩,⟨15557, by decide⟩,⟨15558, by decide⟩,⟨15559, by decide⟩,⟨15560, by decide⟩,⟨15561, by decide⟩,⟨15562, by decide⟩]
def part4 : List (Fin 77381) := [⟨15563, by decide⟩,⟨15564, by decide⟩,⟨15565, by decide⟩,⟨15566, by decide⟩,⟨15567, by decide⟩,⟨15568, by decide⟩,⟨15569, by decide⟩,⟨15570, by decide⟩,⟨15571, by decide⟩,⟨15572, by decide⟩,⟨15573, by decide⟩,⟨15574, by decide⟩,⟨15575, by decide⟩,⟨15576, by decide⟩,⟨15577, by decide⟩,⟨15578, by decide⟩]
def part5 : List (Fin 77381) := [⟨15579, by decide⟩,⟨15580, by decide⟩,⟨15581, by decide⟩,⟨15582, by decide⟩,⟨15583, by decide⟩,⟨15584, by decide⟩,⟨15585, by decide⟩,⟨15586, by decide⟩,⟨15587, by decide⟩,⟨15588, by decide⟩,⟨15589, by decide⟩,⟨15590, by decide⟩,⟨15591, by decide⟩,⟨15592, by decide⟩,⟨15593, by decide⟩,⟨15594, by decide⟩]
def part6 : List (Fin 77381) := [⟨15595, by decide⟩,⟨15596, by decide⟩,⟨15597, by decide⟩,⟨15598, by decide⟩,⟨15599, by decide⟩,⟨15600, by decide⟩,⟨15601, by decide⟩,⟨15602, by decide⟩,⟨15603, by decide⟩,⟨15604, by decide⟩,⟨15605, by decide⟩,⟨15606, by decide⟩,⟨15607, by decide⟩,⟨15608, by decide⟩,⟨15609, by decide⟩,⟨15610, by decide⟩]
def part7 : List (Fin 77381) := [⟨15611, by decide⟩,⟨15612, by decide⟩,⟨15613, by decide⟩,⟨15614, by decide⟩,⟨15615, by decide⟩,⟨15616, by decide⟩,⟨15617, by decide⟩,⟨15618, by decide⟩,⟨15619, by decide⟩,⟨15620, by decide⟩,⟨15621, by decide⟩,⟨15622, by decide⟩,⟨15623, by decide⟩,⟨15624, by decide⟩,⟨15625, by decide⟩,⟨15626, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15499 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15499 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_15499
