import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25577`: IDs 25577 … 25704

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25577 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25577
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25577, by decide⟩,⟨25578, by decide⟩,⟨25579, by decide⟩,⟨25580, by decide⟩,⟨25581, by decide⟩,⟨25582, by decide⟩,⟨25583, by decide⟩,⟨25584, by decide⟩,⟨25585, by decide⟩,⟨25586, by decide⟩,⟨25587, by decide⟩,⟨25588, by decide⟩,⟨25589, by decide⟩,⟨25590, by decide⟩,⟨25591, by decide⟩,⟨25592, by decide⟩]
def part1 : List (Fin 77381) := [⟨25593, by decide⟩,⟨25594, by decide⟩,⟨25595, by decide⟩,⟨25596, by decide⟩,⟨25597, by decide⟩,⟨25598, by decide⟩,⟨25599, by decide⟩,⟨25600, by decide⟩,⟨25601, by decide⟩,⟨25602, by decide⟩,⟨25603, by decide⟩,⟨25604, by decide⟩,⟨25605, by decide⟩,⟨25606, by decide⟩,⟨25607, by decide⟩,⟨25608, by decide⟩]
def part2 : List (Fin 77381) := [⟨25609, by decide⟩,⟨25610, by decide⟩,⟨25611, by decide⟩,⟨25612, by decide⟩,⟨25613, by decide⟩,⟨25614, by decide⟩,⟨25615, by decide⟩,⟨25616, by decide⟩,⟨25617, by decide⟩,⟨25618, by decide⟩,⟨25619, by decide⟩,⟨25620, by decide⟩,⟨25621, by decide⟩,⟨25622, by decide⟩,⟨25623, by decide⟩,⟨25624, by decide⟩]
def part3 : List (Fin 77381) := [⟨25625, by decide⟩,⟨25626, by decide⟩,⟨25627, by decide⟩,⟨25628, by decide⟩,⟨25629, by decide⟩,⟨25630, by decide⟩,⟨25631, by decide⟩,⟨25632, by decide⟩,⟨25633, by decide⟩,⟨25634, by decide⟩,⟨25635, by decide⟩,⟨25636, by decide⟩,⟨25637, by decide⟩,⟨25638, by decide⟩,⟨25639, by decide⟩,⟨25640, by decide⟩]
def part4 : List (Fin 77381) := [⟨25641, by decide⟩,⟨25642, by decide⟩,⟨25643, by decide⟩,⟨25644, by decide⟩,⟨25645, by decide⟩,⟨25646, by decide⟩,⟨25647, by decide⟩,⟨25648, by decide⟩,⟨25649, by decide⟩,⟨25650, by decide⟩,⟨25651, by decide⟩,⟨25652, by decide⟩,⟨25653, by decide⟩,⟨25654, by decide⟩,⟨25655, by decide⟩,⟨25656, by decide⟩]
def part5 : List (Fin 77381) := [⟨25657, by decide⟩,⟨25658, by decide⟩,⟨25659, by decide⟩,⟨25660, by decide⟩,⟨25661, by decide⟩,⟨25662, by decide⟩,⟨25663, by decide⟩,⟨25664, by decide⟩,⟨25665, by decide⟩,⟨25666, by decide⟩,⟨25667, by decide⟩,⟨25668, by decide⟩,⟨25669, by decide⟩,⟨25670, by decide⟩,⟨25671, by decide⟩,⟨25672, by decide⟩]
def part6 : List (Fin 77381) := [⟨25673, by decide⟩,⟨25674, by decide⟩,⟨25675, by decide⟩,⟨25676, by decide⟩,⟨25677, by decide⟩,⟨25678, by decide⟩,⟨25679, by decide⟩,⟨25680, by decide⟩,⟨25681, by decide⟩,⟨25682, by decide⟩,⟨25683, by decide⟩,⟨25684, by decide⟩,⟨25685, by decide⟩,⟨25686, by decide⟩,⟨25687, by decide⟩,⟨25688, by decide⟩]
def part7 : List (Fin 77381) := [⟨25689, by decide⟩,⟨25690, by decide⟩,⟨25691, by decide⟩,⟨25692, by decide⟩,⟨25693, by decide⟩,⟨25694, by decide⟩,⟨25695, by decide⟩,⟨25696, by decide⟩,⟨25697, by decide⟩,⟨25698, by decide⟩,⟨25699, by decide⟩,⟨25700, by decide⟩,⟨25701, by decide⟩,⟨25702, by decide⟩,⟨25703, by decide⟩,⟨25704, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25577 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25577 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25577
