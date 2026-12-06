import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16523`: IDs 16523 … 16650

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16523 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16523
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16523, by decide⟩,⟨16524, by decide⟩,⟨16525, by decide⟩,⟨16526, by decide⟩,⟨16527, by decide⟩,⟨16528, by decide⟩,⟨16529, by decide⟩,⟨16530, by decide⟩,⟨16531, by decide⟩,⟨16532, by decide⟩,⟨16533, by decide⟩,⟨16534, by decide⟩,⟨16535, by decide⟩,⟨16536, by decide⟩,⟨16537, by decide⟩,⟨16538, by decide⟩]
def part1 : List (Fin 77381) := [⟨16539, by decide⟩,⟨16540, by decide⟩,⟨16541, by decide⟩,⟨16542, by decide⟩,⟨16543, by decide⟩,⟨16544, by decide⟩,⟨16545, by decide⟩,⟨16546, by decide⟩,⟨16547, by decide⟩,⟨16548, by decide⟩,⟨16549, by decide⟩,⟨16550, by decide⟩,⟨16551, by decide⟩,⟨16552, by decide⟩,⟨16553, by decide⟩,⟨16554, by decide⟩]
def part2 : List (Fin 77381) := [⟨16555, by decide⟩,⟨16556, by decide⟩,⟨16557, by decide⟩,⟨16558, by decide⟩,⟨16559, by decide⟩,⟨16560, by decide⟩,⟨16561, by decide⟩,⟨16562, by decide⟩,⟨16563, by decide⟩,⟨16564, by decide⟩,⟨16565, by decide⟩,⟨16566, by decide⟩,⟨16567, by decide⟩,⟨16568, by decide⟩,⟨16569, by decide⟩,⟨16570, by decide⟩]
def part3 : List (Fin 77381) := [⟨16571, by decide⟩,⟨16572, by decide⟩,⟨16573, by decide⟩,⟨16574, by decide⟩,⟨16575, by decide⟩,⟨16576, by decide⟩,⟨16577, by decide⟩,⟨16578, by decide⟩,⟨16579, by decide⟩,⟨16580, by decide⟩,⟨16581, by decide⟩,⟨16582, by decide⟩,⟨16583, by decide⟩,⟨16584, by decide⟩,⟨16585, by decide⟩,⟨16586, by decide⟩]
def part4 : List (Fin 77381) := [⟨16587, by decide⟩,⟨16588, by decide⟩,⟨16589, by decide⟩,⟨16590, by decide⟩,⟨16591, by decide⟩,⟨16592, by decide⟩,⟨16593, by decide⟩,⟨16594, by decide⟩,⟨16595, by decide⟩,⟨16596, by decide⟩,⟨16597, by decide⟩,⟨16598, by decide⟩,⟨16599, by decide⟩,⟨16600, by decide⟩,⟨16601, by decide⟩,⟨16602, by decide⟩]
def part5 : List (Fin 77381) := [⟨16603, by decide⟩,⟨16604, by decide⟩,⟨16605, by decide⟩,⟨16606, by decide⟩,⟨16607, by decide⟩,⟨16608, by decide⟩,⟨16609, by decide⟩,⟨16610, by decide⟩,⟨16611, by decide⟩,⟨16612, by decide⟩,⟨16613, by decide⟩,⟨16614, by decide⟩,⟨16615, by decide⟩,⟨16616, by decide⟩,⟨16617, by decide⟩,⟨16618, by decide⟩]
def part6 : List (Fin 77381) := [⟨16619, by decide⟩,⟨16620, by decide⟩,⟨16621, by decide⟩,⟨16622, by decide⟩,⟨16623, by decide⟩,⟨16624, by decide⟩,⟨16625, by decide⟩,⟨16626, by decide⟩,⟨16627, by decide⟩,⟨16628, by decide⟩,⟨16629, by decide⟩,⟨16630, by decide⟩,⟨16631, by decide⟩,⟨16632, by decide⟩,⟨16633, by decide⟩,⟨16634, by decide⟩]
def part7 : List (Fin 77381) := [⟨16635, by decide⟩,⟨16636, by decide⟩,⟨16637, by decide⟩,⟨16638, by decide⟩,⟨16639, by decide⟩,⟨16640, by decide⟩,⟨16641, by decide⟩,⟨16642, by decide⟩,⟨16643, by decide⟩,⟨16644, by decide⟩,⟨16645, by decide⟩,⟨16646, by decide⟩,⟨16647, by decide⟩,⟨16648, by decide⟩,⟨16649, by decide⟩,⟨16650, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16523 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16523 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16523
