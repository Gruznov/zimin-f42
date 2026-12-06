import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48467`: IDs 48467 … 48594

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48467 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48467
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48467, by decide⟩,⟨48468, by decide⟩,⟨48469, by decide⟩,⟨48470, by decide⟩,⟨48471, by decide⟩,⟨48472, by decide⟩,⟨48473, by decide⟩,⟨48474, by decide⟩,⟨48475, by decide⟩,⟨48476, by decide⟩,⟨48477, by decide⟩,⟨48478, by decide⟩,⟨48479, by decide⟩,⟨48480, by decide⟩,⟨48481, by decide⟩,⟨48482, by decide⟩]
def part1 : List (Fin 77381) := [⟨48483, by decide⟩,⟨48484, by decide⟩,⟨48485, by decide⟩,⟨48486, by decide⟩,⟨48487, by decide⟩,⟨48488, by decide⟩,⟨48489, by decide⟩,⟨48490, by decide⟩,⟨48491, by decide⟩,⟨48492, by decide⟩,⟨48493, by decide⟩,⟨48494, by decide⟩,⟨48495, by decide⟩,⟨48496, by decide⟩,⟨48497, by decide⟩,⟨48498, by decide⟩]
def part2 : List (Fin 77381) := [⟨48499, by decide⟩,⟨48500, by decide⟩,⟨48501, by decide⟩,⟨48502, by decide⟩,⟨48503, by decide⟩,⟨48504, by decide⟩,⟨48505, by decide⟩,⟨48506, by decide⟩,⟨48507, by decide⟩,⟨48508, by decide⟩,⟨48509, by decide⟩,⟨48510, by decide⟩,⟨48511, by decide⟩,⟨48512, by decide⟩,⟨48513, by decide⟩,⟨48514, by decide⟩]
def part3 : List (Fin 77381) := [⟨48515, by decide⟩,⟨48516, by decide⟩,⟨48517, by decide⟩,⟨48518, by decide⟩,⟨48519, by decide⟩,⟨48520, by decide⟩,⟨48521, by decide⟩,⟨48522, by decide⟩,⟨48523, by decide⟩,⟨48524, by decide⟩,⟨48525, by decide⟩,⟨48526, by decide⟩,⟨48527, by decide⟩,⟨48528, by decide⟩,⟨48529, by decide⟩,⟨48530, by decide⟩]
def part4 : List (Fin 77381) := [⟨48531, by decide⟩,⟨48532, by decide⟩,⟨48533, by decide⟩,⟨48534, by decide⟩,⟨48535, by decide⟩,⟨48536, by decide⟩,⟨48537, by decide⟩,⟨48538, by decide⟩,⟨48539, by decide⟩,⟨48540, by decide⟩,⟨48541, by decide⟩,⟨48542, by decide⟩,⟨48543, by decide⟩,⟨48544, by decide⟩,⟨48545, by decide⟩,⟨48546, by decide⟩]
def part5 : List (Fin 77381) := [⟨48547, by decide⟩,⟨48548, by decide⟩,⟨48549, by decide⟩,⟨48550, by decide⟩,⟨48551, by decide⟩,⟨48552, by decide⟩,⟨48553, by decide⟩,⟨48554, by decide⟩,⟨48555, by decide⟩,⟨48556, by decide⟩,⟨48557, by decide⟩,⟨48558, by decide⟩,⟨48559, by decide⟩,⟨48560, by decide⟩,⟨48561, by decide⟩,⟨48562, by decide⟩]
def part6 : List (Fin 77381) := [⟨48563, by decide⟩,⟨48564, by decide⟩,⟨48565, by decide⟩,⟨48566, by decide⟩,⟨48567, by decide⟩,⟨48568, by decide⟩,⟨48569, by decide⟩,⟨48570, by decide⟩,⟨48571, by decide⟩,⟨48572, by decide⟩,⟨48573, by decide⟩,⟨48574, by decide⟩,⟨48575, by decide⟩,⟨48576, by decide⟩,⟨48577, by decide⟩,⟨48578, by decide⟩]
def part7 : List (Fin 77381) := [⟨48579, by decide⟩,⟨48580, by decide⟩,⟨48581, by decide⟩,⟨48582, by decide⟩,⟨48583, by decide⟩,⟨48584, by decide⟩,⟨48585, by decide⟩,⟨48586, by decide⟩,⟨48587, by decide⟩,⟨48588, by decide⟩,⟨48589, by decide⟩,⟨48590, by decide⟩,⟨48591, by decide⟩,⟨48592, by decide⟩,⟨48593, by decide⟩,⟨48594, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48467 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48467 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48467
