import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25449`: IDs 25449 … 25576

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25449 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25449
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25449, by decide⟩,⟨25450, by decide⟩,⟨25451, by decide⟩,⟨25452, by decide⟩,⟨25453, by decide⟩,⟨25454, by decide⟩,⟨25455, by decide⟩,⟨25456, by decide⟩,⟨25457, by decide⟩,⟨25458, by decide⟩,⟨25459, by decide⟩,⟨25460, by decide⟩,⟨25461, by decide⟩,⟨25462, by decide⟩,⟨25463, by decide⟩,⟨25464, by decide⟩]
def part1 : List (Fin 77381) := [⟨25465, by decide⟩,⟨25466, by decide⟩,⟨25467, by decide⟩,⟨25468, by decide⟩,⟨25469, by decide⟩,⟨25470, by decide⟩,⟨25471, by decide⟩,⟨25472, by decide⟩,⟨25473, by decide⟩,⟨25474, by decide⟩,⟨25475, by decide⟩,⟨25476, by decide⟩,⟨25477, by decide⟩,⟨25478, by decide⟩,⟨25479, by decide⟩,⟨25480, by decide⟩]
def part2 : List (Fin 77381) := [⟨25481, by decide⟩,⟨25482, by decide⟩,⟨25483, by decide⟩,⟨25484, by decide⟩,⟨25485, by decide⟩,⟨25486, by decide⟩,⟨25487, by decide⟩,⟨25488, by decide⟩,⟨25489, by decide⟩,⟨25490, by decide⟩,⟨25491, by decide⟩,⟨25492, by decide⟩,⟨25493, by decide⟩,⟨25494, by decide⟩,⟨25495, by decide⟩,⟨25496, by decide⟩]
def part3 : List (Fin 77381) := [⟨25497, by decide⟩,⟨25498, by decide⟩,⟨25499, by decide⟩,⟨25500, by decide⟩,⟨25501, by decide⟩,⟨25502, by decide⟩,⟨25503, by decide⟩,⟨25504, by decide⟩,⟨25505, by decide⟩,⟨25506, by decide⟩,⟨25507, by decide⟩,⟨25508, by decide⟩,⟨25509, by decide⟩,⟨25510, by decide⟩,⟨25511, by decide⟩,⟨25512, by decide⟩]
def part4 : List (Fin 77381) := [⟨25513, by decide⟩,⟨25514, by decide⟩,⟨25515, by decide⟩,⟨25516, by decide⟩,⟨25517, by decide⟩,⟨25518, by decide⟩,⟨25519, by decide⟩,⟨25520, by decide⟩,⟨25521, by decide⟩,⟨25522, by decide⟩,⟨25523, by decide⟩,⟨25524, by decide⟩,⟨25525, by decide⟩,⟨25526, by decide⟩,⟨25527, by decide⟩,⟨25528, by decide⟩]
def part5 : List (Fin 77381) := [⟨25529, by decide⟩,⟨25530, by decide⟩,⟨25531, by decide⟩,⟨25532, by decide⟩,⟨25533, by decide⟩,⟨25534, by decide⟩,⟨25535, by decide⟩,⟨25536, by decide⟩,⟨25537, by decide⟩,⟨25538, by decide⟩,⟨25539, by decide⟩,⟨25540, by decide⟩,⟨25541, by decide⟩,⟨25542, by decide⟩,⟨25543, by decide⟩,⟨25544, by decide⟩]
def part6 : List (Fin 77381) := [⟨25545, by decide⟩,⟨25546, by decide⟩,⟨25547, by decide⟩,⟨25548, by decide⟩,⟨25549, by decide⟩,⟨25550, by decide⟩,⟨25551, by decide⟩,⟨25552, by decide⟩,⟨25553, by decide⟩,⟨25554, by decide⟩,⟨25555, by decide⟩,⟨25556, by decide⟩,⟨25557, by decide⟩,⟨25558, by decide⟩,⟨25559, by decide⟩,⟨25560, by decide⟩]
def part7 : List (Fin 77381) := [⟨25561, by decide⟩,⟨25562, by decide⟩,⟨25563, by decide⟩,⟨25564, by decide⟩,⟨25565, by decide⟩,⟨25566, by decide⟩,⟨25567, by decide⟩,⟨25568, by decide⟩,⟨25569, by decide⟩,⟨25570, by decide⟩,⟨25571, by decide⟩,⟨25572, by decide⟩,⟨25573, by decide⟩,⟨25574, by decide⟩,⟨25575, by decide⟩,⟨25576, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25449 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25449 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25449
