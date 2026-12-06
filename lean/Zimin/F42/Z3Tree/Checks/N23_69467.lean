import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69467`: IDs 69467 … 69594

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69467 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69467
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69467, by decide⟩,⟨69468, by decide⟩,⟨69469, by decide⟩,⟨69470, by decide⟩,⟨69471, by decide⟩,⟨69472, by decide⟩,⟨69473, by decide⟩,⟨69474, by decide⟩,⟨69475, by decide⟩,⟨69476, by decide⟩,⟨69477, by decide⟩,⟨69478, by decide⟩,⟨69479, by decide⟩,⟨69480, by decide⟩,⟨69481, by decide⟩,⟨69482, by decide⟩]
def part1 : List (Fin 77381) := [⟨69483, by decide⟩,⟨69484, by decide⟩,⟨69485, by decide⟩,⟨69486, by decide⟩,⟨69487, by decide⟩,⟨69488, by decide⟩,⟨69489, by decide⟩,⟨69490, by decide⟩,⟨69491, by decide⟩,⟨69492, by decide⟩,⟨69493, by decide⟩,⟨69494, by decide⟩,⟨69495, by decide⟩,⟨69496, by decide⟩,⟨69497, by decide⟩,⟨69498, by decide⟩]
def part2 : List (Fin 77381) := [⟨69499, by decide⟩,⟨69500, by decide⟩,⟨69501, by decide⟩,⟨69502, by decide⟩,⟨69503, by decide⟩,⟨69504, by decide⟩,⟨69505, by decide⟩,⟨69506, by decide⟩,⟨69507, by decide⟩,⟨69508, by decide⟩,⟨69509, by decide⟩,⟨69510, by decide⟩,⟨69511, by decide⟩,⟨69512, by decide⟩,⟨69513, by decide⟩,⟨69514, by decide⟩]
def part3 : List (Fin 77381) := [⟨69515, by decide⟩,⟨69516, by decide⟩,⟨69517, by decide⟩,⟨69518, by decide⟩,⟨69519, by decide⟩,⟨69520, by decide⟩,⟨69521, by decide⟩,⟨69522, by decide⟩,⟨69523, by decide⟩,⟨69524, by decide⟩,⟨69525, by decide⟩,⟨69526, by decide⟩,⟨69527, by decide⟩,⟨69528, by decide⟩,⟨69529, by decide⟩,⟨69530, by decide⟩]
def part4 : List (Fin 77381) := [⟨69531, by decide⟩,⟨69532, by decide⟩,⟨69533, by decide⟩,⟨69534, by decide⟩,⟨69535, by decide⟩,⟨69536, by decide⟩,⟨69537, by decide⟩,⟨69538, by decide⟩,⟨69539, by decide⟩,⟨69540, by decide⟩,⟨69541, by decide⟩,⟨69542, by decide⟩,⟨69543, by decide⟩,⟨69544, by decide⟩,⟨69545, by decide⟩,⟨69546, by decide⟩]
def part5 : List (Fin 77381) := [⟨69547, by decide⟩,⟨69548, by decide⟩,⟨69549, by decide⟩,⟨69550, by decide⟩,⟨69551, by decide⟩,⟨69552, by decide⟩,⟨69553, by decide⟩,⟨69554, by decide⟩,⟨69555, by decide⟩,⟨69556, by decide⟩,⟨69557, by decide⟩,⟨69558, by decide⟩,⟨69559, by decide⟩,⟨69560, by decide⟩,⟨69561, by decide⟩,⟨69562, by decide⟩]
def part6 : List (Fin 77381) := [⟨69563, by decide⟩,⟨69564, by decide⟩,⟨69565, by decide⟩,⟨69566, by decide⟩,⟨69567, by decide⟩,⟨69568, by decide⟩,⟨69569, by decide⟩,⟨69570, by decide⟩,⟨69571, by decide⟩,⟨69572, by decide⟩,⟨69573, by decide⟩,⟨69574, by decide⟩,⟨69575, by decide⟩,⟨69576, by decide⟩,⟨69577, by decide⟩,⟨69578, by decide⟩]
def part7 : List (Fin 77381) := [⟨69579, by decide⟩,⟨69580, by decide⟩,⟨69581, by decide⟩,⟨69582, by decide⟩,⟨69583, by decide⟩,⟨69584, by decide⟩,⟨69585, by decide⟩,⟨69586, by decide⟩,⟨69587, by decide⟩,⟨69588, by decide⟩,⟨69589, by decide⟩,⟨69590, by decide⟩,⟨69591, by decide⟩,⟨69592, by decide⟩,⟨69593, by decide⟩,⟨69594, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69467 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69467 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69467
