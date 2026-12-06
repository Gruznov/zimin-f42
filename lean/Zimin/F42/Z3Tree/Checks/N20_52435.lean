import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52435`: IDs 52435 … 52562

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52435 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52435
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52435, by decide⟩,⟨52436, by decide⟩,⟨52437, by decide⟩,⟨52438, by decide⟩,⟨52439, by decide⟩,⟨52440, by decide⟩,⟨52441, by decide⟩,⟨52442, by decide⟩,⟨52443, by decide⟩,⟨52444, by decide⟩,⟨52445, by decide⟩,⟨52446, by decide⟩,⟨52447, by decide⟩,⟨52448, by decide⟩,⟨52449, by decide⟩,⟨52450, by decide⟩]
def part1 : List (Fin 77381) := [⟨52451, by decide⟩,⟨52452, by decide⟩,⟨52453, by decide⟩,⟨52454, by decide⟩,⟨52455, by decide⟩,⟨52456, by decide⟩,⟨52457, by decide⟩,⟨52458, by decide⟩,⟨52459, by decide⟩,⟨52460, by decide⟩,⟨52461, by decide⟩,⟨52462, by decide⟩,⟨52463, by decide⟩,⟨52464, by decide⟩,⟨52465, by decide⟩,⟨52466, by decide⟩]
def part2 : List (Fin 77381) := [⟨52467, by decide⟩,⟨52468, by decide⟩,⟨52469, by decide⟩,⟨52470, by decide⟩,⟨52471, by decide⟩,⟨52472, by decide⟩,⟨52473, by decide⟩,⟨52474, by decide⟩,⟨52475, by decide⟩,⟨52476, by decide⟩,⟨52477, by decide⟩,⟨52478, by decide⟩,⟨52479, by decide⟩,⟨52480, by decide⟩,⟨52481, by decide⟩,⟨52482, by decide⟩]
def part3 : List (Fin 77381) := [⟨52483, by decide⟩,⟨52484, by decide⟩,⟨52485, by decide⟩,⟨52486, by decide⟩,⟨52487, by decide⟩,⟨52488, by decide⟩,⟨52489, by decide⟩,⟨52490, by decide⟩,⟨52491, by decide⟩,⟨52492, by decide⟩,⟨52493, by decide⟩,⟨52494, by decide⟩,⟨52495, by decide⟩,⟨52496, by decide⟩,⟨52497, by decide⟩,⟨52498, by decide⟩]
def part4 : List (Fin 77381) := [⟨52499, by decide⟩,⟨52500, by decide⟩,⟨52501, by decide⟩,⟨52502, by decide⟩,⟨52503, by decide⟩,⟨52504, by decide⟩,⟨52505, by decide⟩,⟨52506, by decide⟩,⟨52507, by decide⟩,⟨52508, by decide⟩,⟨52509, by decide⟩,⟨52510, by decide⟩,⟨52511, by decide⟩,⟨52512, by decide⟩,⟨52513, by decide⟩,⟨52514, by decide⟩]
def part5 : List (Fin 77381) := [⟨52515, by decide⟩,⟨52516, by decide⟩,⟨52517, by decide⟩,⟨52518, by decide⟩,⟨52519, by decide⟩,⟨52520, by decide⟩,⟨52521, by decide⟩,⟨52522, by decide⟩,⟨52523, by decide⟩,⟨52524, by decide⟩,⟨52525, by decide⟩,⟨52526, by decide⟩,⟨52527, by decide⟩,⟨52528, by decide⟩,⟨52529, by decide⟩,⟨52530, by decide⟩]
def part6 : List (Fin 77381) := [⟨52531, by decide⟩,⟨52532, by decide⟩,⟨52533, by decide⟩,⟨52534, by decide⟩,⟨52535, by decide⟩,⟨52536, by decide⟩,⟨52537, by decide⟩,⟨52538, by decide⟩,⟨52539, by decide⟩,⟨52540, by decide⟩,⟨52541, by decide⟩,⟨52542, by decide⟩,⟨52543, by decide⟩,⟨52544, by decide⟩,⟨52545, by decide⟩,⟨52546, by decide⟩]
def part7 : List (Fin 77381) := [⟨52547, by decide⟩,⟨52548, by decide⟩,⟨52549, by decide⟩,⟨52550, by decide⟩,⟨52551, by decide⟩,⟨52552, by decide⟩,⟨52553, by decide⟩,⟨52554, by decide⟩,⟨52555, by decide⟩,⟨52556, by decide⟩,⟨52557, by decide⟩,⟨52558, by decide⟩,⟨52559, by decide⟩,⟨52560, by decide⟩,⟨52561, by decide⟩,⟨52562, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52435 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52435 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52435
