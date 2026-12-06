import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N26_76597`: IDs 76597 … 76724

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76597 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N26_76597
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76597, by decide⟩,⟨76598, by decide⟩,⟨76599, by decide⟩,⟨76600, by decide⟩,⟨76601, by decide⟩,⟨76602, by decide⟩,⟨76603, by decide⟩,⟨76604, by decide⟩,⟨76605, by decide⟩,⟨76606, by decide⟩,⟨76607, by decide⟩,⟨76608, by decide⟩,⟨76609, by decide⟩,⟨76610, by decide⟩,⟨76611, by decide⟩,⟨76612, by decide⟩]
def part1 : List (Fin 77381) := [⟨76613, by decide⟩,⟨76614, by decide⟩,⟨76615, by decide⟩,⟨76616, by decide⟩,⟨76617, by decide⟩,⟨76618, by decide⟩,⟨76619, by decide⟩,⟨76620, by decide⟩,⟨76621, by decide⟩,⟨76622, by decide⟩,⟨76623, by decide⟩,⟨76624, by decide⟩,⟨76625, by decide⟩,⟨76626, by decide⟩,⟨76627, by decide⟩,⟨76628, by decide⟩]
def part2 : List (Fin 77381) := [⟨76629, by decide⟩,⟨76630, by decide⟩,⟨76631, by decide⟩,⟨76632, by decide⟩,⟨76633, by decide⟩,⟨76634, by decide⟩,⟨76635, by decide⟩,⟨76636, by decide⟩,⟨76637, by decide⟩,⟨76638, by decide⟩,⟨76639, by decide⟩,⟨76640, by decide⟩,⟨76641, by decide⟩,⟨76642, by decide⟩,⟨76643, by decide⟩,⟨76644, by decide⟩]
def part3 : List (Fin 77381) := [⟨76645, by decide⟩,⟨76646, by decide⟩,⟨76647, by decide⟩,⟨76648, by decide⟩,⟨76649, by decide⟩,⟨76650, by decide⟩,⟨76651, by decide⟩,⟨76652, by decide⟩,⟨76653, by decide⟩,⟨76654, by decide⟩,⟨76655, by decide⟩,⟨76656, by decide⟩,⟨76657, by decide⟩,⟨76658, by decide⟩,⟨76659, by decide⟩,⟨76660, by decide⟩]
def part4 : List (Fin 77381) := [⟨76661, by decide⟩,⟨76662, by decide⟩,⟨76663, by decide⟩,⟨76664, by decide⟩,⟨76665, by decide⟩,⟨76666, by decide⟩,⟨76667, by decide⟩,⟨76668, by decide⟩,⟨76669, by decide⟩,⟨76670, by decide⟩,⟨76671, by decide⟩,⟨76672, by decide⟩,⟨76673, by decide⟩,⟨76674, by decide⟩,⟨76675, by decide⟩,⟨76676, by decide⟩]
def part5 : List (Fin 77381) := [⟨76677, by decide⟩,⟨76678, by decide⟩,⟨76679, by decide⟩,⟨76680, by decide⟩,⟨76681, by decide⟩,⟨76682, by decide⟩,⟨76683, by decide⟩,⟨76684, by decide⟩,⟨76685, by decide⟩,⟨76686, by decide⟩,⟨76687, by decide⟩,⟨76688, by decide⟩,⟨76689, by decide⟩,⟨76690, by decide⟩,⟨76691, by decide⟩,⟨76692, by decide⟩]
def part6 : List (Fin 77381) := [⟨76693, by decide⟩,⟨76694, by decide⟩,⟨76695, by decide⟩,⟨76696, by decide⟩,⟨76697, by decide⟩,⟨76698, by decide⟩,⟨76699, by decide⟩,⟨76700, by decide⟩,⟨76701, by decide⟩,⟨76702, by decide⟩,⟨76703, by decide⟩,⟨76704, by decide⟩,⟨76705, by decide⟩,⟨76706, by decide⟩,⟨76707, by decide⟩,⟨76708, by decide⟩]
def part7 : List (Fin 77381) := [⟨76709, by decide⟩,⟨76710, by decide⟩,⟨76711, by decide⟩,⟨76712, by decide⟩,⟨76713, by decide⟩,⟨76714, by decide⟩,⟨76715, by decide⟩,⟨76716, by decide⟩,⟨76717, by decide⟩,⟨76718, by decide⟩,⟨76719, by decide⟩,⟨76720, by decide⟩,⟨76721, by decide⟩,⟨76722, by decide⟩,⟨76723, by decide⟩,⟨76724, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76597 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76597 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N26_76597
