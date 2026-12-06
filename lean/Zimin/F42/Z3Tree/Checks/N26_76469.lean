import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N26_76469`: IDs 76469 … 76596

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76469 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N26_76469
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76469, by decide⟩,⟨76470, by decide⟩,⟨76471, by decide⟩,⟨76472, by decide⟩,⟨76473, by decide⟩,⟨76474, by decide⟩,⟨76475, by decide⟩,⟨76476, by decide⟩,⟨76477, by decide⟩,⟨76478, by decide⟩,⟨76479, by decide⟩,⟨76480, by decide⟩,⟨76481, by decide⟩,⟨76482, by decide⟩,⟨76483, by decide⟩,⟨76484, by decide⟩]
def part1 : List (Fin 77381) := [⟨76485, by decide⟩,⟨76486, by decide⟩,⟨76487, by decide⟩,⟨76488, by decide⟩,⟨76489, by decide⟩,⟨76490, by decide⟩,⟨76491, by decide⟩,⟨76492, by decide⟩,⟨76493, by decide⟩,⟨76494, by decide⟩,⟨76495, by decide⟩,⟨76496, by decide⟩,⟨76497, by decide⟩,⟨76498, by decide⟩,⟨76499, by decide⟩,⟨76500, by decide⟩]
def part2 : List (Fin 77381) := [⟨76501, by decide⟩,⟨76502, by decide⟩,⟨76503, by decide⟩,⟨76504, by decide⟩,⟨76505, by decide⟩,⟨76506, by decide⟩,⟨76507, by decide⟩,⟨76508, by decide⟩,⟨76509, by decide⟩,⟨76510, by decide⟩,⟨76511, by decide⟩,⟨76512, by decide⟩,⟨76513, by decide⟩,⟨76514, by decide⟩,⟨76515, by decide⟩,⟨76516, by decide⟩]
def part3 : List (Fin 77381) := [⟨76517, by decide⟩,⟨76518, by decide⟩,⟨76519, by decide⟩,⟨76520, by decide⟩,⟨76521, by decide⟩,⟨76522, by decide⟩,⟨76523, by decide⟩,⟨76524, by decide⟩,⟨76525, by decide⟩,⟨76526, by decide⟩,⟨76527, by decide⟩,⟨76528, by decide⟩,⟨76529, by decide⟩,⟨76530, by decide⟩,⟨76531, by decide⟩,⟨76532, by decide⟩]
def part4 : List (Fin 77381) := [⟨76533, by decide⟩,⟨76534, by decide⟩,⟨76535, by decide⟩,⟨76536, by decide⟩,⟨76537, by decide⟩,⟨76538, by decide⟩,⟨76539, by decide⟩,⟨76540, by decide⟩,⟨76541, by decide⟩,⟨76542, by decide⟩,⟨76543, by decide⟩,⟨76544, by decide⟩,⟨76545, by decide⟩,⟨76546, by decide⟩,⟨76547, by decide⟩,⟨76548, by decide⟩]
def part5 : List (Fin 77381) := [⟨76549, by decide⟩,⟨76550, by decide⟩,⟨76551, by decide⟩,⟨76552, by decide⟩,⟨76553, by decide⟩,⟨76554, by decide⟩,⟨76555, by decide⟩,⟨76556, by decide⟩,⟨76557, by decide⟩,⟨76558, by decide⟩,⟨76559, by decide⟩,⟨76560, by decide⟩,⟨76561, by decide⟩,⟨76562, by decide⟩,⟨76563, by decide⟩,⟨76564, by decide⟩]
def part6 : List (Fin 77381) := [⟨76565, by decide⟩,⟨76566, by decide⟩,⟨76567, by decide⟩,⟨76568, by decide⟩,⟨76569, by decide⟩,⟨76570, by decide⟩,⟨76571, by decide⟩,⟨76572, by decide⟩,⟨76573, by decide⟩,⟨76574, by decide⟩,⟨76575, by decide⟩,⟨76576, by decide⟩,⟨76577, by decide⟩,⟨76578, by decide⟩,⟨76579, by decide⟩,⟨76580, by decide⟩]
def part7 : List (Fin 77381) := [⟨76581, by decide⟩,⟨76582, by decide⟩,⟨76583, by decide⟩,⟨76584, by decide⟩,⟨76585, by decide⟩,⟨76586, by decide⟩,⟨76587, by decide⟩,⟨76588, by decide⟩,⟨76589, by decide⟩,⟨76590, by decide⟩,⟨76591, by decide⟩,⟨76592, by decide⟩,⟨76593, by decide⟩,⟨76594, by decide⟩,⟨76595, by decide⟩,⟨76596, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76469 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76469 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N26_76469
