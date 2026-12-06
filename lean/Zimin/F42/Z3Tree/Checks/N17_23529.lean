import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23529`: IDs 23529 … 23656

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23529 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23529
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23529, by decide⟩,⟨23530, by decide⟩,⟨23531, by decide⟩,⟨23532, by decide⟩,⟨23533, by decide⟩,⟨23534, by decide⟩,⟨23535, by decide⟩,⟨23536, by decide⟩,⟨23537, by decide⟩,⟨23538, by decide⟩,⟨23539, by decide⟩,⟨23540, by decide⟩,⟨23541, by decide⟩,⟨23542, by decide⟩,⟨23543, by decide⟩,⟨23544, by decide⟩]
def part1 : List (Fin 77381) := [⟨23545, by decide⟩,⟨23546, by decide⟩,⟨23547, by decide⟩,⟨23548, by decide⟩,⟨23549, by decide⟩,⟨23550, by decide⟩,⟨23551, by decide⟩,⟨23552, by decide⟩,⟨23553, by decide⟩,⟨23554, by decide⟩,⟨23555, by decide⟩,⟨23556, by decide⟩,⟨23557, by decide⟩,⟨23558, by decide⟩,⟨23559, by decide⟩,⟨23560, by decide⟩]
def part2 : List (Fin 77381) := [⟨23561, by decide⟩,⟨23562, by decide⟩,⟨23563, by decide⟩,⟨23564, by decide⟩,⟨23565, by decide⟩,⟨23566, by decide⟩,⟨23567, by decide⟩,⟨23568, by decide⟩,⟨23569, by decide⟩,⟨23570, by decide⟩,⟨23571, by decide⟩,⟨23572, by decide⟩,⟨23573, by decide⟩,⟨23574, by decide⟩,⟨23575, by decide⟩,⟨23576, by decide⟩]
def part3 : List (Fin 77381) := [⟨23577, by decide⟩,⟨23578, by decide⟩,⟨23579, by decide⟩,⟨23580, by decide⟩,⟨23581, by decide⟩,⟨23582, by decide⟩,⟨23583, by decide⟩,⟨23584, by decide⟩,⟨23585, by decide⟩,⟨23586, by decide⟩,⟨23587, by decide⟩,⟨23588, by decide⟩,⟨23589, by decide⟩,⟨23590, by decide⟩,⟨23591, by decide⟩,⟨23592, by decide⟩]
def part4 : List (Fin 77381) := [⟨23593, by decide⟩,⟨23594, by decide⟩,⟨23595, by decide⟩,⟨23596, by decide⟩,⟨23597, by decide⟩,⟨23598, by decide⟩,⟨23599, by decide⟩,⟨23600, by decide⟩,⟨23601, by decide⟩,⟨23602, by decide⟩,⟨23603, by decide⟩,⟨23604, by decide⟩,⟨23605, by decide⟩,⟨23606, by decide⟩,⟨23607, by decide⟩,⟨23608, by decide⟩]
def part5 : List (Fin 77381) := [⟨23609, by decide⟩,⟨23610, by decide⟩,⟨23611, by decide⟩,⟨23612, by decide⟩,⟨23613, by decide⟩,⟨23614, by decide⟩,⟨23615, by decide⟩,⟨23616, by decide⟩,⟨23617, by decide⟩,⟨23618, by decide⟩,⟨23619, by decide⟩,⟨23620, by decide⟩,⟨23621, by decide⟩,⟨23622, by decide⟩,⟨23623, by decide⟩,⟨23624, by decide⟩]
def part6 : List (Fin 77381) := [⟨23625, by decide⟩,⟨23626, by decide⟩,⟨23627, by decide⟩,⟨23628, by decide⟩,⟨23629, by decide⟩,⟨23630, by decide⟩,⟨23631, by decide⟩,⟨23632, by decide⟩,⟨23633, by decide⟩,⟨23634, by decide⟩,⟨23635, by decide⟩,⟨23636, by decide⟩,⟨23637, by decide⟩,⟨23638, by decide⟩,⟨23639, by decide⟩,⟨23640, by decide⟩]
def part7 : List (Fin 77381) := [⟨23641, by decide⟩,⟨23642, by decide⟩,⟨23643, by decide⟩,⟨23644, by decide⟩,⟨23645, by decide⟩,⟨23646, by decide⟩,⟨23647, by decide⟩,⟨23648, by decide⟩,⟨23649, by decide⟩,⟨23650, by decide⟩,⟨23651, by decide⟩,⟨23652, by decide⟩,⟨23653, by decide⟩,⟨23654, by decide⟩,⟨23655, by decide⟩,⟨23656, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23529 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23529 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23529
