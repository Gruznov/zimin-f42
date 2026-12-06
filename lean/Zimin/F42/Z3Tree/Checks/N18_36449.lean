import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36449`: IDs 36449 … 36576

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36449 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36449
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36449, by decide⟩,⟨36450, by decide⟩,⟨36451, by decide⟩,⟨36452, by decide⟩,⟨36453, by decide⟩,⟨36454, by decide⟩,⟨36455, by decide⟩,⟨36456, by decide⟩,⟨36457, by decide⟩,⟨36458, by decide⟩,⟨36459, by decide⟩,⟨36460, by decide⟩,⟨36461, by decide⟩,⟨36462, by decide⟩,⟨36463, by decide⟩,⟨36464, by decide⟩]
def part1 : List (Fin 77381) := [⟨36465, by decide⟩,⟨36466, by decide⟩,⟨36467, by decide⟩,⟨36468, by decide⟩,⟨36469, by decide⟩,⟨36470, by decide⟩,⟨36471, by decide⟩,⟨36472, by decide⟩,⟨36473, by decide⟩,⟨36474, by decide⟩,⟨36475, by decide⟩,⟨36476, by decide⟩,⟨36477, by decide⟩,⟨36478, by decide⟩,⟨36479, by decide⟩,⟨36480, by decide⟩]
def part2 : List (Fin 77381) := [⟨36481, by decide⟩,⟨36482, by decide⟩,⟨36483, by decide⟩,⟨36484, by decide⟩,⟨36485, by decide⟩,⟨36486, by decide⟩,⟨36487, by decide⟩,⟨36488, by decide⟩,⟨36489, by decide⟩,⟨36490, by decide⟩,⟨36491, by decide⟩,⟨36492, by decide⟩,⟨36493, by decide⟩,⟨36494, by decide⟩,⟨36495, by decide⟩,⟨36496, by decide⟩]
def part3 : List (Fin 77381) := [⟨36497, by decide⟩,⟨36498, by decide⟩,⟨36499, by decide⟩,⟨36500, by decide⟩,⟨36501, by decide⟩,⟨36502, by decide⟩,⟨36503, by decide⟩,⟨36504, by decide⟩,⟨36505, by decide⟩,⟨36506, by decide⟩,⟨36507, by decide⟩,⟨36508, by decide⟩,⟨36509, by decide⟩,⟨36510, by decide⟩,⟨36511, by decide⟩,⟨36512, by decide⟩]
def part4 : List (Fin 77381) := [⟨36513, by decide⟩,⟨36514, by decide⟩,⟨36515, by decide⟩,⟨36516, by decide⟩,⟨36517, by decide⟩,⟨36518, by decide⟩,⟨36519, by decide⟩,⟨36520, by decide⟩,⟨36521, by decide⟩,⟨36522, by decide⟩,⟨36523, by decide⟩,⟨36524, by decide⟩,⟨36525, by decide⟩,⟨36526, by decide⟩,⟨36527, by decide⟩,⟨36528, by decide⟩]
def part5 : List (Fin 77381) := [⟨36529, by decide⟩,⟨36530, by decide⟩,⟨36531, by decide⟩,⟨36532, by decide⟩,⟨36533, by decide⟩,⟨36534, by decide⟩,⟨36535, by decide⟩,⟨36536, by decide⟩,⟨36537, by decide⟩,⟨36538, by decide⟩,⟨36539, by decide⟩,⟨36540, by decide⟩,⟨36541, by decide⟩,⟨36542, by decide⟩,⟨36543, by decide⟩,⟨36544, by decide⟩]
def part6 : List (Fin 77381) := [⟨36545, by decide⟩,⟨36546, by decide⟩,⟨36547, by decide⟩,⟨36548, by decide⟩,⟨36549, by decide⟩,⟨36550, by decide⟩,⟨36551, by decide⟩,⟨36552, by decide⟩,⟨36553, by decide⟩,⟨36554, by decide⟩,⟨36555, by decide⟩,⟨36556, by decide⟩,⟨36557, by decide⟩,⟨36558, by decide⟩,⟨36559, by decide⟩,⟨36560, by decide⟩]
def part7 : List (Fin 77381) := [⟨36561, by decide⟩,⟨36562, by decide⟩,⟨36563, by decide⟩,⟨36564, by decide⟩,⟨36565, by decide⟩,⟨36566, by decide⟩,⟨36567, by decide⟩,⟨36568, by decide⟩,⟨36569, by decide⟩,⟨36570, by decide⟩,⟨36571, by decide⟩,⟨36572, by decide⟩,⟨36573, by decide⟩,⟨36574, by decide⟩,⟨36575, by decide⟩,⟨36576, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36449 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36449 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36449
