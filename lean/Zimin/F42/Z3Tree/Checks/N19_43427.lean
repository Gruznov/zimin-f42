import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43427`: IDs 43427 … 43554

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43427 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43427
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43427, by decide⟩,⟨43428, by decide⟩,⟨43429, by decide⟩,⟨43430, by decide⟩,⟨43431, by decide⟩,⟨43432, by decide⟩,⟨43433, by decide⟩,⟨43434, by decide⟩,⟨43435, by decide⟩,⟨43436, by decide⟩,⟨43437, by decide⟩,⟨43438, by decide⟩,⟨43439, by decide⟩,⟨43440, by decide⟩,⟨43441, by decide⟩,⟨43442, by decide⟩]
def part1 : List (Fin 77381) := [⟨43443, by decide⟩,⟨43444, by decide⟩,⟨43445, by decide⟩,⟨43446, by decide⟩,⟨43447, by decide⟩,⟨43448, by decide⟩,⟨43449, by decide⟩,⟨43450, by decide⟩,⟨43451, by decide⟩,⟨43452, by decide⟩,⟨43453, by decide⟩,⟨43454, by decide⟩,⟨43455, by decide⟩,⟨43456, by decide⟩,⟨43457, by decide⟩,⟨43458, by decide⟩]
def part2 : List (Fin 77381) := [⟨43459, by decide⟩,⟨43460, by decide⟩,⟨43461, by decide⟩,⟨43462, by decide⟩,⟨43463, by decide⟩,⟨43464, by decide⟩,⟨43465, by decide⟩,⟨43466, by decide⟩,⟨43467, by decide⟩,⟨43468, by decide⟩,⟨43469, by decide⟩,⟨43470, by decide⟩,⟨43471, by decide⟩,⟨43472, by decide⟩,⟨43473, by decide⟩,⟨43474, by decide⟩]
def part3 : List (Fin 77381) := [⟨43475, by decide⟩,⟨43476, by decide⟩,⟨43477, by decide⟩,⟨43478, by decide⟩,⟨43479, by decide⟩,⟨43480, by decide⟩,⟨43481, by decide⟩,⟨43482, by decide⟩,⟨43483, by decide⟩,⟨43484, by decide⟩,⟨43485, by decide⟩,⟨43486, by decide⟩,⟨43487, by decide⟩,⟨43488, by decide⟩,⟨43489, by decide⟩,⟨43490, by decide⟩]
def part4 : List (Fin 77381) := [⟨43491, by decide⟩,⟨43492, by decide⟩,⟨43493, by decide⟩,⟨43494, by decide⟩,⟨43495, by decide⟩,⟨43496, by decide⟩,⟨43497, by decide⟩,⟨43498, by decide⟩,⟨43499, by decide⟩,⟨43500, by decide⟩,⟨43501, by decide⟩,⟨43502, by decide⟩,⟨43503, by decide⟩,⟨43504, by decide⟩,⟨43505, by decide⟩,⟨43506, by decide⟩]
def part5 : List (Fin 77381) := [⟨43507, by decide⟩,⟨43508, by decide⟩,⟨43509, by decide⟩,⟨43510, by decide⟩,⟨43511, by decide⟩,⟨43512, by decide⟩,⟨43513, by decide⟩,⟨43514, by decide⟩,⟨43515, by decide⟩,⟨43516, by decide⟩,⟨43517, by decide⟩,⟨43518, by decide⟩,⟨43519, by decide⟩,⟨43520, by decide⟩,⟨43521, by decide⟩,⟨43522, by decide⟩]
def part6 : List (Fin 77381) := [⟨43523, by decide⟩,⟨43524, by decide⟩,⟨43525, by decide⟩,⟨43526, by decide⟩,⟨43527, by decide⟩,⟨43528, by decide⟩,⟨43529, by decide⟩,⟨43530, by decide⟩,⟨43531, by decide⟩,⟨43532, by decide⟩,⟨43533, by decide⟩,⟨43534, by decide⟩,⟨43535, by decide⟩,⟨43536, by decide⟩,⟨43537, by decide⟩,⟨43538, by decide⟩]
def part7 : List (Fin 77381) := [⟨43539, by decide⟩,⟨43540, by decide⟩,⟨43541, by decide⟩,⟨43542, by decide⟩,⟨43543, by decide⟩,⟨43544, by decide⟩,⟨43545, by decide⟩,⟨43546, by decide⟩,⟨43547, by decide⟩,⟨43548, by decide⟩,⟨43549, by decide⟩,⟨43550, by decide⟩,⟨43551, by decide⟩,⟨43552, by decide⟩,⟨43553, by decide⟩,⟨43554, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43427 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43427 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43427
