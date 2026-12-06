import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55451`: IDs 55451 … 55578

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55451 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55451
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55451, by decide⟩,⟨55452, by decide⟩,⟨55453, by decide⟩,⟨55454, by decide⟩,⟨55455, by decide⟩,⟨55456, by decide⟩,⟨55457, by decide⟩,⟨55458, by decide⟩,⟨55459, by decide⟩,⟨55460, by decide⟩,⟨55461, by decide⟩,⟨55462, by decide⟩,⟨55463, by decide⟩,⟨55464, by decide⟩,⟨55465, by decide⟩,⟨55466, by decide⟩]
def part1 : List (Fin 77381) := [⟨55467, by decide⟩,⟨55468, by decide⟩,⟨55469, by decide⟩,⟨55470, by decide⟩,⟨55471, by decide⟩,⟨55472, by decide⟩,⟨55473, by decide⟩,⟨55474, by decide⟩,⟨55475, by decide⟩,⟨55476, by decide⟩,⟨55477, by decide⟩,⟨55478, by decide⟩,⟨55479, by decide⟩,⟨55480, by decide⟩,⟨55481, by decide⟩,⟨55482, by decide⟩]
def part2 : List (Fin 77381) := [⟨55483, by decide⟩,⟨55484, by decide⟩,⟨55485, by decide⟩,⟨55486, by decide⟩,⟨55487, by decide⟩,⟨55488, by decide⟩,⟨55489, by decide⟩,⟨55490, by decide⟩,⟨55491, by decide⟩,⟨55492, by decide⟩,⟨55493, by decide⟩,⟨55494, by decide⟩,⟨55495, by decide⟩,⟨55496, by decide⟩,⟨55497, by decide⟩,⟨55498, by decide⟩]
def part3 : List (Fin 77381) := [⟨55499, by decide⟩,⟨55500, by decide⟩,⟨55501, by decide⟩,⟨55502, by decide⟩,⟨55503, by decide⟩,⟨55504, by decide⟩,⟨55505, by decide⟩,⟨55506, by decide⟩,⟨55507, by decide⟩,⟨55508, by decide⟩,⟨55509, by decide⟩,⟨55510, by decide⟩,⟨55511, by decide⟩,⟨55512, by decide⟩,⟨55513, by decide⟩,⟨55514, by decide⟩]
def part4 : List (Fin 77381) := [⟨55515, by decide⟩,⟨55516, by decide⟩,⟨55517, by decide⟩,⟨55518, by decide⟩,⟨55519, by decide⟩,⟨55520, by decide⟩,⟨55521, by decide⟩,⟨55522, by decide⟩,⟨55523, by decide⟩,⟨55524, by decide⟩,⟨55525, by decide⟩,⟨55526, by decide⟩,⟨55527, by decide⟩,⟨55528, by decide⟩,⟨55529, by decide⟩,⟨55530, by decide⟩]
def part5 : List (Fin 77381) := [⟨55531, by decide⟩,⟨55532, by decide⟩,⟨55533, by decide⟩,⟨55534, by decide⟩,⟨55535, by decide⟩,⟨55536, by decide⟩,⟨55537, by decide⟩,⟨55538, by decide⟩,⟨55539, by decide⟩,⟨55540, by decide⟩,⟨55541, by decide⟩,⟨55542, by decide⟩,⟨55543, by decide⟩,⟨55544, by decide⟩,⟨55545, by decide⟩,⟨55546, by decide⟩]
def part6 : List (Fin 77381) := [⟨55547, by decide⟩,⟨55548, by decide⟩,⟨55549, by decide⟩,⟨55550, by decide⟩,⟨55551, by decide⟩,⟨55552, by decide⟩,⟨55553, by decide⟩,⟨55554, by decide⟩,⟨55555, by decide⟩,⟨55556, by decide⟩,⟨55557, by decide⟩,⟨55558, by decide⟩,⟨55559, by decide⟩,⟨55560, by decide⟩,⟨55561, by decide⟩,⟨55562, by decide⟩]
def part7 : List (Fin 77381) := [⟨55563, by decide⟩,⟨55564, by decide⟩,⟨55565, by decide⟩,⟨55566, by decide⟩,⟨55567, by decide⟩,⟨55568, by decide⟩,⟨55569, by decide⟩,⟨55570, by decide⟩,⟨55571, by decide⟩,⟨55572, by decide⟩,⟨55573, by decide⟩,⟨55574, by decide⟩,⟨55575, by decide⟩,⟨55576, by decide⟩,⟨55577, by decide⟩,⟨55578, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55451 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55451 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55451
