import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30433`: IDs 30433 … 30560

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30433 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30433
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30433, by decide⟩,⟨30434, by decide⟩,⟨30435, by decide⟩,⟨30436, by decide⟩,⟨30437, by decide⟩,⟨30438, by decide⟩,⟨30439, by decide⟩,⟨30440, by decide⟩,⟨30441, by decide⟩,⟨30442, by decide⟩,⟨30443, by decide⟩,⟨30444, by decide⟩,⟨30445, by decide⟩,⟨30446, by decide⟩,⟨30447, by decide⟩,⟨30448, by decide⟩]
def part1 : List (Fin 77381) := [⟨30449, by decide⟩,⟨30450, by decide⟩,⟨30451, by decide⟩,⟨30452, by decide⟩,⟨30453, by decide⟩,⟨30454, by decide⟩,⟨30455, by decide⟩,⟨30456, by decide⟩,⟨30457, by decide⟩,⟨30458, by decide⟩,⟨30459, by decide⟩,⟨30460, by decide⟩,⟨30461, by decide⟩,⟨30462, by decide⟩,⟨30463, by decide⟩,⟨30464, by decide⟩]
def part2 : List (Fin 77381) := [⟨30465, by decide⟩,⟨30466, by decide⟩,⟨30467, by decide⟩,⟨30468, by decide⟩,⟨30469, by decide⟩,⟨30470, by decide⟩,⟨30471, by decide⟩,⟨30472, by decide⟩,⟨30473, by decide⟩,⟨30474, by decide⟩,⟨30475, by decide⟩,⟨30476, by decide⟩,⟨30477, by decide⟩,⟨30478, by decide⟩,⟨30479, by decide⟩,⟨30480, by decide⟩]
def part3 : List (Fin 77381) := [⟨30481, by decide⟩,⟨30482, by decide⟩,⟨30483, by decide⟩,⟨30484, by decide⟩,⟨30485, by decide⟩,⟨30486, by decide⟩,⟨30487, by decide⟩,⟨30488, by decide⟩,⟨30489, by decide⟩,⟨30490, by decide⟩,⟨30491, by decide⟩,⟨30492, by decide⟩,⟨30493, by decide⟩,⟨30494, by decide⟩,⟨30495, by decide⟩,⟨30496, by decide⟩]
def part4 : List (Fin 77381) := [⟨30497, by decide⟩,⟨30498, by decide⟩,⟨30499, by decide⟩,⟨30500, by decide⟩,⟨30501, by decide⟩,⟨30502, by decide⟩,⟨30503, by decide⟩,⟨30504, by decide⟩,⟨30505, by decide⟩,⟨30506, by decide⟩,⟨30507, by decide⟩,⟨30508, by decide⟩,⟨30509, by decide⟩,⟨30510, by decide⟩,⟨30511, by decide⟩,⟨30512, by decide⟩]
def part5 : List (Fin 77381) := [⟨30513, by decide⟩,⟨30514, by decide⟩,⟨30515, by decide⟩,⟨30516, by decide⟩,⟨30517, by decide⟩,⟨30518, by decide⟩,⟨30519, by decide⟩,⟨30520, by decide⟩,⟨30521, by decide⟩,⟨30522, by decide⟩,⟨30523, by decide⟩,⟨30524, by decide⟩,⟨30525, by decide⟩,⟨30526, by decide⟩,⟨30527, by decide⟩,⟨30528, by decide⟩]
def part6 : List (Fin 77381) := [⟨30529, by decide⟩,⟨30530, by decide⟩,⟨30531, by decide⟩,⟨30532, by decide⟩,⟨30533, by decide⟩,⟨30534, by decide⟩,⟨30535, by decide⟩,⟨30536, by decide⟩,⟨30537, by decide⟩,⟨30538, by decide⟩,⟨30539, by decide⟩,⟨30540, by decide⟩,⟨30541, by decide⟩,⟨30542, by decide⟩,⟨30543, by decide⟩,⟨30544, by decide⟩]
def part7 : List (Fin 77381) := [⟨30545, by decide⟩,⟨30546, by decide⟩,⟨30547, by decide⟩,⟨30548, by decide⟩,⟨30549, by decide⟩,⟨30550, by decide⟩,⟨30551, by decide⟩,⟨30552, by decide⟩,⟨30553, by decide⟩,⟨30554, by decide⟩,⟨30555, by decide⟩,⟨30556, by decide⟩,⟨30557, by decide⟩,⟨30558, by decide⟩,⟨30559, by decide⟩,⟨30560, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30433 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30433 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30433
